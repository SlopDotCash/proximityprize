#!/usr/bin/env python3
"""Check renderer completion and stage outputs in a fresh directory outside the project."""

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time
import unittest
import urllib.request


def require_success(result):
    if result != "success":
        raise ValueError(f"Blueprint rendering did not succeed: {result or 'missing result'}")


def fetch_run_jobs():
    """The jobs of this workflow run attempt, from the GitHub REST API."""
    api = os.environ.get("GITHUB_API_URL", "https://api.github.com")
    jobs = []
    page = 1
    while True:
        url = (f"{api}/repos/{os.environ['GITHUB_REPOSITORY']}/actions/runs/"
               f"{os.environ['GITHUB_RUN_ID']}/attempts/{os.environ.get('GITHUB_RUN_ATTEMPT', '1')}"
               f"/jobs?per_page=100&page={page}")
        request = urllib.request.Request(url, headers={
            "Accept": "application/vnd.github+json",
            "Authorization": f"Bearer {os.environ['GITHUB_TOKEN']}",
        })
        with urllib.request.urlopen(request, timeout=30) as response:
            payload = json.load(response)
        # A malformed payload is a transient API failure the caller retries;
        # report it as ValueError so a KeyError from a missing environment
        # variable above is not mistaken for one and polled for 45 minutes.
        # `type(...) is int`, not isinstance: a bool total_count reads as
        # 0/1 and truncates pagination after the first page, as do a
        # negative or missing total_count; all are malformed payloads the
        # caller retries, not a complete job list.
        if not isinstance(payload, dict) or not isinstance(payload.get("jobs"), list) \
                or not all(isinstance(job, dict) for job in payload["jobs"]) \
                or type(payload.get("total_count")) is not int \
                or payload["total_count"] < 0 \
                or payload["total_count"] < len(jobs) + len(payload["jobs"]):
            raise ValueError(f"malformed jobs payload: {payload!r:.200}")
        batch = payload["jobs"]
        jobs.extend(batch)
        # per_page=100 is the API maximum; a run with more jobs (e.g. a
        # matrix) puts the blueprint job on a later page, and reading only
        # page one would wait out the whole timeout despite its success.
        if len(jobs) == payload["total_count"]:
            return jobs
        if not batch:
            raise ValueError("empty jobs page before total_count was reached")
        page += 1


def wait_for_job(name, fetch=fetch_run_jobs, timeout=2700, interval=15, sleep=time.sleep,
                 clock=time.monotonic):
    """Wait until the job `name` of this run completes, and return its conclusion.

    The build job starts alongside the renderer instead of after it and waits here only when it
    reaches the steps that read the rendered outputs. A job that never appears or never finishes
    within `timeout` seconds yields no conclusion, which `require_success` rejects."""
    # The deadline is wall-clock, not a sum of sleeps: each fetch may itself
    # block for up to its 30-second request timeout, so counting only the
    # sleeps would let the wait run far past `timeout` when the API hangs.
    deadline = clock() + timeout
    while True:
        try:
            jobs = fetch()
        except (OSError, ValueError) as error:
            # A transient API failure (including a malformed payload, which
            # fetch_run_jobs reports as ValueError); the timeout still bounds
            # the wait.  A KeyError here is a missing environment variable:
            # permanent, so it propagates instead of polling to the timeout.
            print(f"Could not read the run's jobs yet: {error}", file=sys.stderr)
            jobs = []
        matching = [job for job in jobs if job.get("name") == name]
        for job in matching:
            if job.get("status") == "completed" \
                    and (job.get("conclusion") or "") != "success":
                return job.get("conclusion") or ""
        if matching and all(job.get("status") == "completed" for job in matching):
            return "success"
        remaining = deadline - clock()
        if remaining <= 0:
            return ""
        sleep(min(interval, remaining))


def require_plain_path(project, relative):
    """Reject symlinked or hard-linked build paths before reading or writing them.

    A hard link has no target to inspect, but a generated file with more
    than one link is also reachable from outside the output tree, so
    staging it would copy that outside file into the artifact. A FIFO,
    device, or socket at the path itself is not generated output either:
    it is neither file nor directory, so it passed this guard, and the
    copyfile that publishes onto it (build/site/blueprint.pdf, the
    src/web.bbl bibliography) blocks opening it instead of failing.
    """
    path = project
    for part in relative.parts:
        path = path / part
        if path.is_symlink():
            raise ValueError(f"Generated output path is a symlink: {path.relative_to(project)}")
        if path.exists() and not path.is_dir() and not path.is_file():
            raise ValueError(
                f"Generated output path is not a regular file or directory: "
                f"{path.relative_to(project)}")
        if path.is_file() and path.stat().st_nlink > 1:
            raise ValueError(f"Generated output path is a hard link: {path.relative_to(project)}")


def require_web_tree(project, relative, require_index=True):
    require_plain_path(project, relative)
    source = project / relative
    if not source.is_dir():
        raise ValueError(f"Missing generated output: {relative}")
    if require_index:
        require_plain_path(project, relative / "index.html")
        if not (source / "index.html").is_file():
            raise ValueError(f"Missing generated output: {relative}/index.html")
    for path in source.rglob("*"):
        # A FIFO or device is not generated output either: copytree would
        # block opening it instead of staging the artifact.
        if (
            path.is_symlink()
            or not (path.is_dir() or path.is_file())
            or (path.is_file() and path.stat().st_nlink > 1)
            or {".git", ".lake"}.intersection(path.relative_to(project).parts)
        ):
            raise ValueError(f"Unexpected generated output: {path.relative_to(project)}")


def drop_stale_tree(project, relative):
    """Remove a previous render or the regular file left by an interrupted one."""
    require_plain_path(project, relative)
    path = project / relative
    if path.is_dir():
        shutil.rmtree(path)
    elif path.is_file():
        path.unlink()
    elif path.exists():
        raise ValueError(f"Unexpected generated output: {relative}")


def render_blueprint(project, run=subprocess.run):
    """Use leanblueprint's renderer commands with our explicit source directory.

    The upstream CLI fixes its root at `<git root>/blueprint`, even when called
    from another directory. Keep its PDF/bibliography/HTML sequence here instead.
    https://github.com/PatrickMassot/leanblueprint/blob/master/leanblueprint/client.py
    """
    blueprint = Path("website/blueprint")
    site = Path("build/site")
    for relative in (blueprint / "src", blueprint / "print", blueprint / "web",
                     blueprint / "print/print.pdf", blueprint / "print/print.bbl",
                     blueprint / "src/web.bbl", blueprint / "lean_decls",
                     site, site / "blueprint", site / "blueprint.pdf"):
        require_plain_path(project, relative)
    # Validate the directory shape before dropping the previous render:
    # a missing source tree or a regular file squatting on print/web/site
    # was only discovered after the stale site tree and PDF had already
    # been deleted, so a misconfigured run destroyed the last good
    # artifact and then failed without rendering anything.
    if not (project / blueprint / "src").is_dir():
        raise ValueError(f"Missing generated output: {blueprint / 'src'}")
    for relative in (blueprint / "print", blueprint / "web", site):
        path = project / relative
        if path.exists() and not path.is_dir():
            raise ValueError(f"Generated output path is not a directory: {relative}")
    drop_stale_tree(project, site / "blueprint")
    (project / site / "blueprint.pdf").unlink(missing_ok=True)
    if (project / blueprint / "web").is_dir():
        # Pre-render this only rejects symlinked/cache paths before the tools
        # write into the tree; a stale or empty tree is regenerated below, so
        # its index.html is required only from the post-render check.
        require_web_tree(project, blueprint / "web", require_index=False)
    source = project / blueprint / "src"
    (project / blueprint / "print").mkdir(exist_ok=True)
    # A bibliography left by an earlier render is not evidence this render
    # produces one. Drop the stale copies first, so that when latexmk no
    # longer emits print.bbl (for example the bibliography was removed)
    # plastex cannot silently reuse the previous render's references. The
    # same holds for print.pdf and lean_decls: without dropping them, a
    # render whose tools exit 0 without writing either file would pass the
    # post-render existence checks below and publish the previous render's
    # PDF and declaration list.
    for stale in (blueprint / "print/print.bbl", blueprint / "src/web.bbl",
                  blueprint / "print/print.pdf", blueprint / "lean_decls"):
        require_plain_path(project, stale)
        (project / stale).unlink(missing_ok=True)
    run(["latexmk", "-output-directory=../print"], cwd=source, check=True)
    bibliography = blueprint / "print/print.bbl"
    if (project / bibliography).exists():
        require_plain_path(project, bibliography)
        require_plain_path(project, blueprint / "src/web.bbl")
        shutil.copyfile(project / bibliography, source / "web.bbl")
    # A stale index or asset must not count as output from this render.
    drop_stale_tree(project, blueprint / "web")
    (project / blueprint / "web").mkdir(parents=True)
    run(["plastex", "-c", "plastex.cfg", "web.tex"], cwd=source, check=True)
    pdf = blueprint / "print/print.pdf"
    require_plain_path(project, pdf)
    if not (project / pdf).is_file():
        raise ValueError(f"Missing generated output: {pdf}")
    require_plain_path(project, blueprint / "lean_decls")
    if not (project / blueprint / "lean_decls").is_file():
        raise ValueError("Missing generated output: website/blueprint/lean_decls")
    require_web_tree(project, blueprint / "web")
    (project / site).mkdir(parents=True, exist_ok=True)
    shutil.copyfile(project / pdf, project / site / "blueprint.pdf")
    drop_stale_tree(project, site / "blueprint")
    shutil.copytree(project / blueprint / "web", project / site / "blueprint", symlinks=True)


def stage_artifact(project, output):
    if output.resolve().is_relative_to(project.resolve()):
        raise ValueError("The artifact output directory must be outside the project")
    files = (Path("website/blueprint/lean_decls"), Path("build/site/blueprint.pdf"))
    web = Path("build/site/blueprint")
    for relative in (*files, web):
        require_plain_path(project, relative)
        source = project / relative
        if not (source.is_dir() if relative == web else source.is_file()):
            raise ValueError(f"Missing generated output: {relative}")
    require_web_tree(project, web)
    output.mkdir(parents=True, exist_ok=False)
    try:
        for relative in files:
            target = output / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(project / relative, target)
        shutil.copytree(project / web, output / web, symlinks=True)
    except BaseException:
        # A half-staged artifact looks like output and blocks every retry
        # (the directory now exists); remove the directory we created.
        shutil.rmtree(output, ignore_errors=True)
        raise


class BlueprintCITests(unittest.TestCase):
    def test_only_success_is_accepted(self):
        for result in ("failure", "cancelled", "skipped", "", None, "unexpected"):
            with self.subTest(result=result):
                with self.assertRaisesRegex(ValueError, "Blueprint rendering did not succeed"):
                    require_success(result)
        require_success("success")

    def test_waiting_returns_the_named_job_conclusion_once_completed(self):
        polls = iter([
            [],
            [{"name": "blueprint", "status": "in_progress", "conclusion": None}],
            [{"name": "build", "status": "completed", "conclusion": "success"},
             {"name": "blueprint", "status": "completed", "conclusion": "failure"}],
        ])
        sleeps = []
        self.assertEqual(
            wait_for_job("blueprint", fetch=lambda: next(polls), sleep=sleeps.append), "failure")
        self.assertEqual(len(sleeps), 2)

    def test_fetch_run_jobs_reads_every_page(self):
        pages = {
            1: {"total_count": 101, "jobs": [{"name": f"job-{i}"} for i in range(100)]},
            2: {"total_count": 101, "jobs": [{"name": "blueprint", "status": "completed",
                                              "conclusion": "success"}]},
        }

        class Response:
            def __init__(self, payload):
                self.payload = payload

            def __enter__(self):
                return self

            def __exit__(self, *args):
                return False

            def read(self):
                return json.dumps(self.payload).encode()

        def fake_urlopen(request, timeout):
            return Response(pages[int(request.full_url.rsplit("page=", 1)[1])])

        env = {"GITHUB_REPOSITORY": "o/r", "GITHUB_RUN_ID": "1", "GITHUB_TOKEN": "t"}
        old_env = {key: os.environ.get(key) for key in env}
        old_urlopen = urllib.request.urlopen
        os.environ.update(env)
        urllib.request.urlopen = fake_urlopen
        try:
            jobs = fetch_run_jobs()
        finally:
            urllib.request.urlopen = old_urlopen
            for key, value in old_env.items():
                if value is None:
                    os.environ.pop(key, None)
                else:
                    os.environ[key] = value
        self.assertEqual(len(jobs), 101)
        self.assertEqual(jobs[-1]["name"], "blueprint")

    def test_waiting_retries_after_a_malformed_jobs_payload(self):
        polls = iter([
            ValueError("invalid JSON"),
            ValueError("malformed jobs payload"),
            [{"name": "blueprint", "status": "completed", "conclusion": "success"}],
        ])

        def fetch():
            item = next(polls)
            if isinstance(item, Exception):
                raise item
            return item

        sleeps = []
        self.assertEqual(
            wait_for_job("blueprint", fetch=fetch, sleep=sleeps.append), "success")
        self.assertEqual(len(sleeps), 2)

    def test_waiting_times_out_without_a_conclusion(self):
        now = [0.0]
        sleeps = []

        def sleep(seconds):
            sleeps.append(seconds)
            now[0] += seconds

        result = wait_for_job(
            "blueprint", fetch=lambda: [{"name": "blueprint", "status": "queued"}],
            timeout=30, interval=15, sleep=sleep, clock=lambda: now[0])
        self.assertEqual(result, "")
        self.assertEqual(sleeps, [15, 15])
        with self.assertRaises(ValueError):
            require_success(result)

    def test_slow_fetches_count_against_the_timeout(self):
        # Each fetch may block for its 30-second request timeout; that time
        # must count against the wait budget, not just the sleeps between
        # polls, or a hanging API stretches the wait far past `timeout`.
        now = [0.0]
        sleeps = []
        fetches = []

        def fetch():
            fetches.append(now[0])
            now[0] += 20  # a slow API response
            return [{"name": "blueprint", "status": "queued"}]

        def sleep(seconds):
            sleeps.append(seconds)
            now[0] += seconds

        result = wait_for_job(
            "blueprint", fetch=fetch, timeout=30, interval=15,
            sleep=sleep, clock=lambda: now[0])
        self.assertEqual(result, "")
        self.assertEqual(sleeps, [10])
        self.assertEqual(len(fetches), 2)

    def fixture(self, directory):
        project = Path(directory) / "project"
        for name, data in (
            ("website/blueprint/lean_decls", "Nat.add"),
            ("build/site/blueprint.pdf", "%PDF"),
            ("build/site/blueprint/index.html", "<html></html>"),
            ("build/site/blueprint/assets/style.css", "body {}"),
            ("build/site/blueprint/.nojekyll", ""),
            ("build/site/blueprint/.assets/hidden.css", "body {}"),
            (".lake/build/private", "not an output"),
            (".git/config", "not an output"),
            ("env/credentials", "not an output"),
        ):
            path = project / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(data)
        return project, Path(directory) / "artifact"

    def test_staging_copies_only_generated_outputs(self):
        with tempfile.TemporaryDirectory(prefix="arklib-blueprint-ci-") as directory:
            project, output = self.fixture(directory)
            stage_artifact(project, output)
            self.assertEqual(
                {str(path.relative_to(output)) for path in output.rglob("*") if path.is_file()},
                {"website/blueprint/lean_decls", "build/site/blueprint.pdf",
                 "build/site/blueprint/index.html", "build/site/blueprint/assets/style.css",
                 "build/site/blueprint/.nojekyll", "build/site/blueprint/.assets/hidden.css"},
            )
            self.assertEqual((output / "website/blueprint/lean_decls").read_text(), "Nat.add")
            with self.assertRaises(FileExistsError):
                stage_artifact(project, output)

    def test_staging_rejects_output_inside_the_project(self):
        for relative in ("artifact", "build/site/blueprint/artifact"):
            with self.subTest(relative=relative):
                with tempfile.TemporaryDirectory(prefix="arklib-blueprint-ci-") as directory:
                    project, _ = self.fixture(directory)
                    output = project / relative
                    with self.assertRaisesRegex(ValueError, "outside the project"):
                        stage_artifact(project, output)
                    self.assertFalse(output.exists())

    def test_staging_rejects_missing_linked_and_cache_outputs(self):
        for malformed in (
            "missing", "missing_index", "linked_file", "hardlinked_file", "linked_directory",
            "linked_website", "linked_blueprint", "linked_build", "linked_site", "cache", "git",
            "fifo",
        ):
            with self.subTest(malformed=malformed):
                with tempfile.TemporaryDirectory(prefix="arklib-blueprint-ci-") as directory:
                    project, output = self.fixture(directory)
                    if malformed == "missing":
                        (project / "website/blueprint/lean_decls").unlink()
                    elif malformed == "missing_index":
                        (project / "build/site/blueprint/index.html").unlink()
                    elif malformed == "linked_file":
                        (project / "build/site/blueprint.pdf").unlink()
                        (project / "build/site/blueprint.pdf").symlink_to(project / ".git/config")
                    elif malformed == "hardlinked_file":
                        os.link(project / ".git/config", project / "build/site/blueprint/leak")
                    elif malformed == "linked_directory":
                        (project / "build/site/blueprint/leak").symlink_to(project / ".lake")
                    elif malformed.startswith("linked_"):
                        name = {"linked_website": "website", "linked_blueprint": "website/blueprint",
                                "linked_build": "build", "linked_site": "build/site"}[malformed]
                        destination = Path(directory) / "outside"
                        shutil.move(str(project / name), destination)
                        (project / name).symlink_to(destination, target_is_directory=True)
                    elif malformed == "fifo":
                        os.mkfifo(project / "build/site/blueprint/pipe")
                    else:
                        name = ".git" if malformed == "git" else ".lake"
                        (project / "build/site/blueprint" / name).mkdir()
                    with self.assertRaises(ValueError):
                        stage_artifact(project, output)
                    self.assertFalse(output.exists())

    def test_render_uses_moved_sources_and_copies_bibliography_before_html(self):
        with tempfile.TemporaryDirectory(prefix="arklib-blueprint-render-") as directory:
            project = Path(directory) / "project"
            source = project / "website/blueprint/src"
            source.mkdir(parents=True)
            # A stale empty web tree from an earlier run is regenerated, not fatal.
            (project / "website/blueprint/web").mkdir(parents=True)
            calls = []

            def run(command, cwd, check):
                self.assertEqual(cwd, source)
                self.assertTrue(check)
                calls.append(command)
                if command[0] == "latexmk":
                    (source.parent / "print/print.pdf").write_text("%PDF")
                    (source.parent / "print/print.bbl").write_text("bibliography")
                else:
                    self.assertEqual((source / "web.bbl").read_text(), "bibliography")
                    (source.parent / "web/index.html").write_text("<html></html>")
                    (source.parent / "lean_decls").write_text("Nat.add")

            render_blueprint(project, run=run)
            self.assertEqual(calls, [["latexmk", "-output-directory=../print"],
                                     ["plastex", "-c", "plastex.cfg", "web.tex"]])
            self.assertEqual((project / "build/site/blueprint.pdf").read_text(), "%PDF")
            self.assertTrue((project / "build/site/blueprint/index.html").is_file())
            self.assertFalse((project / "blueprint").exists())

    def test_render_does_not_reuse_a_stale_bibliography(self):
        with tempfile.TemporaryDirectory(prefix="arklib-blueprint-render-") as directory:
            project = Path(directory) / "project"
            source = project / "website/blueprint/src"
            source.mkdir(parents=True)
            (source.parent / "print").mkdir()
            (source.parent / "print/print.bbl").write_text("stale bibliography")
            (source / "web.bbl").write_text("stale bibliography")

            def run(command, cwd, check):
                if command[0] == "latexmk":
                    # This render produces no print.bbl: the bibliography is gone.
                    (source.parent / "print/print.pdf").write_text("%PDF")
                else:
                    self.assertFalse((source / "web.bbl").exists())
                    (source.parent / "web/index.html").write_text("<html></html>")
                    (source.parent / "lean_decls").write_text("Nat.add")

            render_blueprint(project, run=run)
            self.assertFalse((source / "web.bbl").exists())

    def test_render_does_not_publish_a_stale_pdf(self):
        with tempfile.TemporaryDirectory(prefix="arklib-blueprint-render-") as directory:
            project = Path(directory) / "project"
            source = project / "website/blueprint/src"
            source.mkdir(parents=True)
            (source.parent / "print").mkdir()
            (source.parent / "print/print.pdf").write_text("stale pdf")

            def run(command, cwd, check):
                if command[0] == "plastex":
                    # latexmk exited 0 above without writing print.pdf.
                    (source.parent / "web/index.html").write_text("<html></html>")
                    (source.parent / "lean_decls").write_text("Nat.add")

            with self.assertRaisesRegex(
                    ValueError, "Missing generated output: website/blueprint/print/print.pdf"):
                render_blueprint(project, run=run)
            self.assertFalse((project / "build/site/blueprint.pdf").exists())

    def test_render_rejects_a_web_tree_without_an_index(self):
        with tempfile.TemporaryDirectory(prefix="arklib-blueprint-render-") as directory:
            project = Path(directory) / "project"
            source = project / "website/blueprint/src"
            source.mkdir(parents=True)

            def run(command, cwd, check):
                if command[0] == "latexmk":
                    (source.parent / "print/print.pdf").write_text("%PDF")
                else:
                    # plastex exits 0 but writes no index.html.
                    (source.parent / "web/assets").mkdir(parents=True, exist_ok=True)
                    (source.parent / "web/assets/style.css").write_text("body {}")
                    (source.parent / "lean_decls").write_text("Nat.add")

            with self.assertRaisesRegex(
                    ValueError, "Missing generated output: website/blueprint/web/index.html"):
                render_blueprint(project, run=run)
            self.assertFalse((project / "build/site/blueprint.pdf").exists())

    def test_render_rejects_a_stale_index_a_rerun_did_not_regenerate(self):
        with tempfile.TemporaryDirectory(prefix="arklib-blueprint-render-") as directory:
            project = Path(directory) / "project"
            source = project / "website/blueprint/src"
            source.mkdir(parents=True)
            web = project / "website/blueprint/web"
            web.mkdir(parents=True)
            (web / "index.html").write_text("<html>stale</html>")

            def run(command, cwd, check):
                if command[0] == "latexmk":
                    (source.parent / "print/print.pdf").write_text("%PDF")
                else:
                    # plastex exits 0 writing assets but no index.html; the
                    # stale index from the earlier render must not pass.
                    (source.parent / "web/assets").mkdir(parents=True, exist_ok=True)
                    (source.parent / "web/assets/style.css").write_text("body {}")
                    (source.parent / "lean_decls").write_text("Nat.add")

            with self.assertRaisesRegex(
                    ValueError, "Missing generated output: website/blueprint/web/index.html"):
                render_blueprint(project, run=run)
            self.assertFalse((project / "build/site/blueprint/index.html").exists())

    def test_render_failure_does_not_publish_stale_outputs(self):
        with tempfile.TemporaryDirectory(prefix="arklib-blueprint-render-") as directory:
            project = Path(directory) / "project"
            (project / "website/blueprint/src").mkdir(parents=True)

            def fail(command, **kwargs):
                raise subprocess.CalledProcessError(1, command)

            with self.assertRaises(subprocess.CalledProcessError):
                render_blueprint(project, run=fail)
            self.assertFalse((project / "build/site/blueprint.pdf").exists())

    def test_render_missing_source_preserves_previous_site(self):
        with tempfile.TemporaryDirectory(prefix="arklib-blueprint-render-") as directory:
            project = Path(directory) / "project"
            (project / "build/site/blueprint").mkdir(parents=True)
            (project / "build/site/blueprint/index.html").write_text("previous")
            (project / "build/site/blueprint.pdf").write_text("previous pdf")
            calls = []
            with self.assertRaisesRegex(ValueError, "Missing generated output"):
                render_blueprint(project, run=lambda *args, **kwargs: calls.append(args))
            self.assertEqual(calls, [])
            self.assertEqual(
                (project / "build/site/blueprint/index.html").read_text(), "previous")
            self.assertEqual(
                (project / "build/site/blueprint.pdf").read_text(), "previous pdf")

    def test_render_file_squatting_on_print_preserves_previous_site(self):
        with tempfile.TemporaryDirectory(prefix="arklib-blueprint-render-") as directory:
            project = Path(directory) / "project"
            (project / "website/blueprint/src").mkdir(parents=True)
            (project / "website/blueprint/print").write_text("not a directory")
            (project / "build/site/blueprint").mkdir(parents=True)
            (project / "build/site/blueprint/index.html").write_text("previous")
            (project / "build/site/blueprint.pdf").write_text("previous pdf")
            calls = []
            with self.assertRaisesRegex(ValueError, "not a directory"):
                render_blueprint(project, run=lambda *args, **kwargs: calls.append(args))
            self.assertEqual(calls, [])
            self.assertEqual(
                (project / "build/site/blueprint/index.html").read_text(), "previous")
            self.assertEqual(
                (project / "build/site/blueprint.pdf").read_text(), "previous pdf")

    def test_render_rejects_output_symlinks_before_running_tools(self):
        with tempfile.TemporaryDirectory(prefix="arklib-blueprint-render-") as directory:
            project = Path(directory) / "project"
            (project / "website/blueprint/src").mkdir(parents=True)
            (project / "website/blueprint/print").mkdir()
            outside = Path(directory) / "outside"
            outside.write_text("preserve me")
            (project / "website/blueprint/print/print.pdf").symlink_to(outside)
            calls = []
            with self.assertRaisesRegex(ValueError, "symlink"):
                render_blueprint(project, run=lambda *args, **kwargs: calls.append(args))
            self.assertEqual(calls, [])
            self.assertEqual(outside.read_text(), "preserve me")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "command", choices=("render", "wait-for-success", "stage-artifact", "self-test"))
    parser.add_argument("output", nargs="?", type=Path)
    arguments = parser.parse_args()
    if arguments.output is not None and arguments.command != "stage-artifact":
        # Only stage-artifact takes an output directory; dropping a stray
        # one let a mistyped render/wait invocation run anyway.
        parser.error(f"{arguments.command} does not take an output argument")
    if arguments.command == "self-test":
        suite = unittest.defaultTestLoader.loadTestsFromTestCase(BlueprintCITests)
        return 0 if unittest.TextTestRunner(verbosity=2).run(suite).wasSuccessful() else 1
    try:
        if arguments.command == "wait-for-success":
            require_success(wait_for_job("blueprint"))
        elif arguments.command == "render":
            render_blueprint(Path.cwd())
        else:
            if arguments.output is None:
                parser.error("stage-artifact requires an output directory")
            stage_artifact(Path.cwd(), arguments.output)
    except KeyError as error:
        print(f"missing required environment variable: {error.args[0]}",
              file=sys.stderr)
        return 1
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        print(error, file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
