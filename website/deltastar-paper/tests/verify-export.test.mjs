import test from "node:test";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { copyFileSync, mkdirSync, mkdtempSync, rmSync, symlinkSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

const script = fileURLToPath(new URL("../scripts/verify-export.mjs", import.meta.url));

function fixture(t, { blobPath, blobRef = "abc123", asset = "/_next/static/chunk.js", linkSource, linkAsset, records, omitAsset, extraHtml = "" }) {
  const parent = mkdtempSync(join(tmpdir(), "verify-export-"));
  t.after(() => rmSync(parent, { recursive: true, force: true }));
  const root = join(parent, "repo");
  const site = join(root, "website/deltastar-paper");
  const write = (path, value) => {
    mkdirSync(dirname(path), { recursive: true });
    writeFileSync(path, value);
  };
  mkdirSync(join(site, "scripts"), { recursive: true });
  copyFileSync(script, join(site, "scripts/verify-export.mjs"));
  write(join(parent, "outside-secret.txt"), "outside the repository\n");
  write(join(root, "docs/my file.md"), "in the repository\n");
  write(join(root, "docs/plain.md"), "in the repository\n");
  write(join(site, "data/research.json"), JSON.stringify({ sourceCommit: "abc123", records: records ?? [{ radius: "0.12345" }] }));
  write(join(site, "out/_next/static/chunk.js"), "chunk\n");
  write(join(site, "out/_next/static/my chunk.js"), "chunk\n");
  const onboarding = [
    ["mission.md", "docs/contributing/agent-workflows/MISSION.md", "mission-version: 1\n"],
    ["skill.md", "docs/contributing/agent-workflows/claude/proximity-prize/SKILL.md", "bootstrap-version: 1\n"],
    ["codex.md", "docs/contributing/agent-workflows/codex/AGENTS.md", "bootstrap-version: 1\n"],
  ];
  for (const [name, source, value] of onboarding) {
    write(join(root, source), value);
    write(join(site, "out", name), value);
  }
  if (linkSource) symlinkSync(linkSource === "outside" ? join(parent, "outside-secret.txt") : join(root, "docs/plain.md"), join(root, "docs/link.md"));
  if (linkAsset) symlinkSync(linkAsset === "outside" ? join(parent, "outside-secret.txt") : join(site, "out/_next/static/chunk.js"), join(site, "out/_next/static/link.js"));
  write(
    join(site, "out/index.html"),
    `<html><head><link rel="canonical" href="https://proximityprize.pages.dev"></head><body>` +
      `<p>prize conjecture remains open 0.12345</p>` +
      `<a href="https://github.com/SlopDotCash/proximityprize/blob/${blobRef}/${blobPath}">source</a>` +
      `${omitAsset ? "" : `<script src="${asset}"></script>`}${extraHtml}</body></html>`,
  );
  return spawnSync(process.execPath, [join(site, "scripts/verify-export.mjs")], { encoding: "utf8" });
}

test("verify-export rejects a research source link that escapes the repository", (t) => {
  const result = fixture(t, { blobPath: "../outside-secret.txt" });
  assert.notEqual(result.status, 0, result.stdout + result.stderr);
  assert.match(result.stderr, /Missing research source/);
});

test("verify-export accepts a percent-encoded research source path", (t) => {
  const result = fixture(t, { blobPath: "docs/my%20file.md" });
  assert.equal(result.status, 0, result.stdout + result.stderr);
});

test("verify-export rejects an exported asset that escapes _next", (t) => {
  const result = fixture(t, { blobPath: "docs/plain.md", asset: "/_next/../mission.md" });
  assert.notEqual(result.status, 0, result.stdout + result.stderr);
  assert.match(result.stderr, /Missing exported asset/);
});

test("verify-export accepts a percent-encoded exported asset path", (t) => {
  const result = fixture(t, { blobPath: "docs/plain.md", asset: "/_next/static/my%20chunk.js" });
  assert.equal(result.status, 0, result.stdout + result.stderr);
});

test("verify-export ignores URL fragments and queries when checking paths", (t) => {
  const result = fixture(t, { blobPath: "docs/plain.md#L1", asset: "/_next/static/chunk.js?v=1" });
  assert.equal(result.status, 0, result.stdout + result.stderr);
});

test("verify-export rejects a research source symlink that escapes the repository", (t) => {
  const result = fixture(t, { blobPath: "docs/link.md", linkSource: "outside" });
  assert.notEqual(result.status, 0, result.stdout + result.stderr);
  assert.match(result.stderr, /Missing research source/);
});

test("verify-export rejects an exported asset symlink that escapes _next", (t) => {
  const result = fixture(t, { blobPath: "docs/plain.md", asset: "/_next/static/link.js", linkAsset: "outside" });
  assert.notEqual(result.status, 0, result.stdout + result.stderr);
  assert.match(result.stderr, /Missing exported asset/);
});

test("verify-export accepts symlinks that stay inside the repository and _next", (t) => {
  const result = fixture(t, { blobPath: "docs/link.md", asset: "/_next/static/link.js", linkSource: "inside", linkAsset: "inside" });
  assert.equal(result.status, 0, result.stdout + result.stderr);
});

test("verify-export rejects an external _next asset with a local namesake", (t) => {
  const result = fixture(t, {
    blobPath: "docs/plain.md",
    asset: "https://evil.example/_next/static/chunk.js",
  });
  assert.notEqual(result.status, 0, result.stdout + result.stderr);
  assert.match(result.stderr, /External exported asset/);
});

test("verify-export resolves the served asset origin and pathname", (t) => {
  for (const asset of ["//evil.example/_next/static/chunk.js", "  https://evil.example/_next/static/chunk.js",
                       "/other?path=/_next/static/chunk.js", "/other/_next/static/chunk.js"]) {
    const result = fixture(t, { blobPath: "docs/plain.md", asset });
    assert.notEqual(result.status, 0, asset);
    assert.match(result.stderr, /(External|Missing) exported asset/);
  }
  const result = fixture(t, { blobPath: "docs/plain.md",
    asset: "https://proximityprize.pages.dev/_next/static/chunk.js" });
  assert.equal(result.status, 0, result.stdout + result.stderr);
});

test("verify-export rejects an empty research records list", (t) => {
  const result = fixture(t, { blobPath: "docs/plain.md", records: [] });
  assert.notEqual(result.status, 0, result.stdout + result.stderr);
  assert.match(result.stderr, /at least one certificate record/);
});

test("verify-export rejects an export with no _next assets", (t) => {
  const result = fixture(t, { blobPath: "docs/plain.md", omitAsset: true });
  assert.notEqual(result.status, 0, result.stdout + result.stderr);
  assert.match(result.stderr, /no _next assets/);
});

test("verify-export checks single-quoted, unquoted, and uppercase attributes", (t) => {
  // All three spellings are valid HTML a browser honours; matching only
  // lowercase double-quoted attributes let a broken anchor, a duplicate
  // id, and a missing asset verify as a good export.
  for (const [extraHtml, message] of [
    ["<a href='#nowhere'>x</a>", /Broken anchor nowhere/],
    ["<a HREF=#nowhere>x</a>", /Broken anchor nowhere/],
    ["<section id='dup'></section><section ID=dup></section>", /Duplicate section IDs/],
    ["<script src='/_next/static/missing.js'></script>", /Missing exported asset/],
    ["<link href=/_next/static/missing.css>", /Missing exported asset/],
  ]) {
    const result = fixture(t, { blobPath: "docs/plain.md", extraHtml });
    assert.notEqual(result.status, 0, extraHtml + result.stdout + result.stderr);
    assert.match(result.stderr, message);
  }
});

test("verify-export does not count data-id as an anchor target", (t) => {
  const result = fixture(t, {
    blobPath: "docs/plain.md",
    extraHtml: '<div data-id="target"></div><a href="#target">x</a>',
  });
  assert.notEqual(result.status, 0, result.stdout + result.stderr);
  assert.match(result.stderr, /Broken anchor target/);
});

test("verify-export checks blob links whose ref is not a hex commit", (t) => {
  // A branch or tag name (or an uppercase-hex commit) is not [a-f0-9]+, so
  // a missing research source linked that way verified as a good export.
  for (const blobRef of ["main", "v1.2.3", "ABC123"]) {
    const result = fixture(t, { blobRef, blobPath: "docs/missing.md" });
    assert.notEqual(result.status, 0, blobRef + result.stdout + result.stderr);
    assert.match(result.stderr, /Missing research source/);
  }
});

test("verify-export accepts branch blob links to an existing source", (t) => {
  for (const blobRef of ["main", "feature/foo"]) {
    const result = fixture(t, { blobRef, blobPath: "docs/plain.md" });
    assert.equal(result.status, 0, blobRef + result.stdout + result.stderr);
  }
});

test("verify-export accepts a percent-encoded anchor to a non-ASCII id", (t) => {
  // A browser percent-decodes the fragment before matching ids, so
  // #caf%C3%A9 reaches id="café"; comparing the raw fragment reported
  // that working anchor as broken and failed a good export.
  const result = fixture(t, {
    blobPath: "docs/plain.md",
    extraHtml: '<section id="café"></section><a href="#caf%C3%A9">x</a>',
  });
  assert.equal(result.status, 0, result.stdout + result.stderr);
});

test("verify-export matches the raw fragment before decoding it", (t) => {
  // A browser tries the raw fragment first, so #100%25 reaches id="100%25".
  const result = fixture(t, {
    blobPath: "docs/plain.md",
    extraHtml: '<section id="100%25"></section><a href="#100%25">x</a>',
  });
  assert.equal(result.status, 0, result.stdout + result.stderr);
});

test("verify-export replaces invalid UTF-8 in a fragment as a browser does", (t) => {
  // #%FF decodes to the byte 0xFF, which UTF-8 decoding turns into U+FFFD.
  const result = fixture(t, {
    blobPath: "docs/plain.md",
    extraHtml: '<section id="�"></section><a href="#%FF">x</a>',
  });
  assert.equal(result.status, 0, result.stdout + result.stderr);
});

test("verify-export rejects a decoded fragment that matches no id", (t) => {
  const result = fixture(t, {
    blobPath: "docs/plain.md",
    extraHtml: '<section id="café"></section><a href="#caf%C3">x</a>',
  });
  assert.notEqual(result.status, 0, result.stdout + result.stderr);
  assert.match(result.stderr, /Broken anchor caf%C3/);
});
