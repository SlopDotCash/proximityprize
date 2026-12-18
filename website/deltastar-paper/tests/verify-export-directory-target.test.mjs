import test from "node:test";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { copyFileSync, mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

const script = fileURLToPath(new URL("../scripts/verify-export.mjs", import.meta.url));

// A directory target exists and is contained, so the old existence-only
// check verified it: a truncated asset URL (/_next/static) and a blob
// link to a directory (docs/) both passed as a good export even though
// neither can be served as the asset/source file being checked.
function fixture(t, { blobPath = "docs/plain.md", asset = "/_next/static/chunk.js" } = {}) {
  const parent = mkdtempSync(join(tmpdir(), "verify-export-directory-"));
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
      `<a href="https://github.com/SlopDotCash/proximityprize/blob/abc123/${blobPath}">source</a>` +
      `<script src="${asset}"></script></body></html>`,
  );
  return spawnSync(process.execPath, [join(site, "scripts/verify-export.mjs")], { encoding: "utf8" });
}

test("verify-export rejects an exported asset that resolves to a directory", (t) => {
  const result = fixture(t, { asset: "/_next/static" });
  assert.notEqual(result.status, 0, result.stdout + result.stderr);
  assert.match(result.stderr, /Missing exported asset/);
});

test("verify-export rejects a research source link that resolves to a directory", (t) => {
  const result = fixture(t, { blobPath: "docs" });
  assert.notEqual(result.status, 0, result.stdout + result.stderr);
  assert.match(result.stderr, /Missing research source/);
});

test("verify-export still accepts regular asset and source files", (t) => {
  const result = fixture(t);
  assert.equal(result.status, 0, result.stdout + result.stderr);
});
