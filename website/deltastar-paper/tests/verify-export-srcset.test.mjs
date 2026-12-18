import test from "node:test";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { copyFileSync, mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

// A responsive image (or an image preload) names the asset the browser
// actually loads in srcset/imagesrcset, not src/href. verify-export
// scanned only src/href, so a missing /_next/ srcset candidate verified
// as a good export, and an export whose only _next reference was a
// srcset failed the no-assets check.
const script = fileURLToPath(new URL("../scripts/verify-export.mjs", import.meta.url));

function fixture(t, { extraHtml = "", omitAsset = false } = {}) {
  const parent = mkdtempSync(join(tmpdir(), "verify-export-srcset-"));
  t.after(() => rmSync(parent, { recursive: true, force: true }));
  const root = join(parent, "repo");
  const site = join(root, "website/deltastar-paper");
  const write = (path, value) => {
    mkdirSync(dirname(path), { recursive: true });
    writeFileSync(path, value);
  };
  mkdirSync(join(site, "scripts"), { recursive: true });
  copyFileSync(script, join(site, "scripts/verify-export.mjs"));
  write(join(root, "docs/plain.md"), "in the repository\n");
  write(join(site, "data/research.json"),
    JSON.stringify({ sourceCommit: "abc123", records: [{ radius: "0.12345" }] }));
  write(join(site, "out/_next/static/chunk.js"), "chunk\n");
  write(join(site, "out/_next/static/small.png"), "png\n");
  const onboarding = [
    ["mission.md", "docs/contributing/agent-workflows/MISSION.md", "mission-version: 1\n"],
    ["skill.md", "docs/contributing/agent-workflows/claude/proximity-prize/SKILL.md", "bootstrap-version: 1\n"],
    ["codex.md", "docs/contributing/agent-workflows/codex/AGENTS.md", "bootstrap-version: 1\n"],
  ];
  for (const [name, source, value] of onboarding) {
    write(join(root, source), value);
    write(join(site, "out", name), value);
  }
  write(
    join(site, "out/index.html"),
    `<html><head><link rel="canonical" href="https://proximityprize.pages.dev"></head><body>` +
      `<p>prize conjecture remains open 0.12345</p>` +
      `<a href="https://github.com/SlopDotCash/proximityprize/blob/abc123/docs/plain.md">source</a>` +
      `${omitAsset ? "" : `<script src="/_next/static/chunk.js"></script>`}${extraHtml}</body></html>`,
  );
  return spawnSync(process.execPath, [join(site, "scripts/verify-export.mjs")], { encoding: "utf8" });
}

test("verify-export rejects a missing _next asset named only by srcset", (t) => {
  for (const extraHtml of [
    `<img srcset="/_next/static/missing.png 1x, /_next/static/small.png 2x">`,
    `<link rel="preload" as="image" imagesrcset="/_next/static/missing.png 1x">`,
    `<img srcset="https://evil.example/_next/static/small.png 1x">`,
  ]) {
    const result = fixture(t, { extraHtml });
    assert.notEqual(result.status, 0, extraHtml + result.stdout + result.stderr);
    assert.match(result.stderr, /(External|Missing) exported asset/);
  }
});

test("verify-export accepts an export whose only _next asset is a srcset", (t) => {
  const result = fixture(t, {
    omitAsset: true,
    extraHtml: `<img srcset="/_next/static/small.png 1x, /_next/static/chunk.js 2x">`,
  });
  assert.equal(result.status, 0, result.stdout + result.stderr);
});

test("verify-export splits srcset candidates like the HTML parser", (t) => {
  // A data: candidate carries a comma inside its URL; it is not a
  // separator, and the _next candidate after it is still checked.
  const result = fixture(t, {
    extraHtml: `<img srcset="data:image/png;base64,iVBORw0KGgo= 1x, /_next/static/small.png 2x">`,
  });
  assert.equal(result.status, 0, result.stdout + result.stderr);
});
