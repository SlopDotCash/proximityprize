"""Reference URLs are webpages/PDFs, not local files or unbounded downloads."""
import importlib.util
import sys
import types
import unittest
from pathlib import Path
from unittest.mock import patch

# sorry-tracker.py imports the Gemini client at module level; stub it so the
# fetch helper can be tested without the separate tracker requirements.
sys.modules.setdefault("google", types.ModuleType("google"))
sys.modules.setdefault("google.generativeai", types.ModuleType("google.generativeai"))

SPEC = importlib.util.spec_from_file_location(
    "sorry_tracker", Path(__file__).resolve().parents[1] / "sorry-tracker.py"
)
tracker = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(tracker)


class FakeResponse:
    def __init__(self, raw, final_url="https://example.com/paper.pdf"):
        self.raw = raw
        self.final_url = final_url

    def geturl(self):
        return self.final_url

    def __enter__(self):
        return self

    def __exit__(self, *exc):
        return False

    def read(self, size=-1):
        return self.raw if size < 0 else self.raw[:size]


class FetchUrlsContentTests(unittest.TestCase):
    def test_non_http_schemes_are_rejected_without_fetching(self):
        with patch.object(tracker.urllib.request, "urlopen") as urlopen:
            for url in ("file:///etc/passwd", "ftp://example.com/paper.pdf"):
                with self.subTest(url=url), self.assertRaises(SystemExit):
                    tracker.fetch_urls_content([url])
        urlopen.assert_not_called()

    def test_oversized_reference_is_rejected(self):
        raw = b"x" * (tracker.MAX_REFERENCE_BYTES + 1)
        with patch.object(
            tracker.urllib.request, "urlopen", return_value=FakeResponse(raw)
        ), self.assertRaises(SystemExit):
            tracker.fetch_urls_content(["https://example.com/paper.pdf"])

    def test_redirect_to_file_url_is_rejected_without_reading(self):
        response = FakeResponse(b"secret", final_url="file:///etc/passwd")
        with patch.object(
            tracker.urllib.request, "urlopen", return_value=response
        ), self.assertRaises(SystemExit):
            tracker.fetch_urls_content(["https://example.com/redirect"])

    def test_small_https_reference_is_returned(self):
        with patch.object(
            tracker.urllib.request, "urlopen", return_value=FakeResponse(b"paper")
        ):
            text = tracker.fetch_urls_content(["https://example.com/paper.pdf"])
        self.assertIn("paper", text)


if __name__ == "__main__":
    unittest.main()
