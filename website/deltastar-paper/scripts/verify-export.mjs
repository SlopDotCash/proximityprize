import { existsSync } from "node:fs";
// Validate the actual static artifact, not just the Next compilation.
import { readFileSync, realpathSync, writeFileSync } from "node:fs";
import { isAbsolute, relative, resolve, sep } from "node:path";
import { createHash } from "node:crypto";
import { fileURLToPath } from "node:url";

const site = fileURLToPath(new URL("../", import.meta.url));
const root = resolve(site, "../..");
const out = resolve(site, "out");
const html = readFileSync(resolve(out, "index.html"), "utf8");
const research = JSON.parse(readFileSync(resolve(site, "data/research.json"), "utf8"));
const fail = (message) => { throw new Error(message); };
const contained = (base, urlPath) => {
  let decoded;
  try { decoded = decodeURIComponent(urlPath.split(/[?#]/)[0]); } catch { return false; }
  const target = resolve(base, decoded);
  const rel = relative(base, target);
  if (rel === "" || rel === ".." || rel.startsWith(`..${sep}`) || isAbsolute(rel)) return false;
  // The lexical check alone lets a symlink inside the base point outside it; compare real
  // paths (realpath of the base too, so a symlinked base such as macOS /tmp still works).
  // A missing target or base throws here and counts as not contained.
  let realBase, realTarget;
  try { realBase = realpathSync(base); realTarget = realpathSync(target); } catch { return false; }
  const realRel = relative(realBase, realTarget);
  return realRel !== "" && realRel !== ".." && !realRel.startsWith(`..${sep}`) && !isAbsolute(realRel);
};
if (!html.includes("https://proximityprize.pages.dev") || !html.includes("prize conjecture remains open")) fail("Missing canonical URL or open status");
if (/deltastar\.computer|deltastar-paper\.pages\.dev|lalalune\/ArkLib|degen mode/i.test(html)) fail("Obsolete site copy");
// An empty records list would make the radius check below vacuous and
// still log "four research rows": a shrunken research.json must fail here,
// not verify an export with no certificate rows at all.
if (!Array.isArray(research.records) || research.records.length === 0
    || research.records.some((row) => typeof row?.radius !== "string" || !row.radius)) {
  fail("research.json must list at least one certificate record with a radius");
}
for (const row of research.records) if (!html.includes(row.radius)) fail(`Missing certificate radius ${row.radius}`);
// The manifest below stamps research.sourceCommit as its commit; a missing
// or non-string value was silently dropped by JSON.stringify, so the
// export verified and wrote a manifest with no commit key -- which the
// live readback then rejects, after the deploy this check gates.
if (typeof research.sourceCommit !== "string" || !research.sourceCommit.trim()) {
  fail("research.json must name its sourceCommit");
}
// Attribute names are case-insensitive and values may be double-quoted,
// single-quoted, or unquoted; matching only lowercase double-quoted
// attributes let a broken anchor, duplicate id, or missing asset in any
// other spelling verify as a good export. The lookbehind keeps `data-id`
// (and friends) from counting as the attribute itself.
// Attributes quoted inside an HTML comment or a script/style body are
// sample text, not document attributes: scanning the raw HTML failed a
// good export over a commented-out anchor or a script string naming a
// /_next/ asset. Drop comments and those bodies, keeping the opening
// tags so a real <script src="/_next/..."> still counts as an asset.
const markup = html
  .replace(/<!--[\s\S]*?-->/g, "")
  .replace(/(<(?:script|style)\b(?:[^>"']|"[^"]*"|'[^']*')*>)[\s\S]*?(?:<\/(?:script|style)\s*>|$)/gi, "$1");
const attributes = (name, text = markup) =>
  [...text.matchAll(new RegExp(`(?<![-\\w])${name}\\s*=\\s*(?:"([^"]*)"|'([^']*)'|([^\\s"'=<>]+))`, "gi"))]
    .map((m) => m[1] ?? m[2] ?? m[3]);
const ids = attributes("id").filter(Boolean);
if (new Set(ids).size !== ids.length) fail("Duplicate section IDs");
for (const href of attributes("href")) {
  if (href.startsWith("#") && href.length > 1 && !ids.includes(href.slice(1))) {
    fail(`Broken anchor ${href.slice(1)}`);
  }
}
for (const href of attributes("href")) {
  const blob = href.match(/^https:\/\/github\.com\/SlopDotCash\/proximityprize\/blob\/([^?#]+)/i);
  if (!blob) continue;
  const [ref, ...parts] = blob[1].split("/");
  // For a nested branch, find the first repository directory. Never
  // discard a missing path prefix for a commit, main or a version tag.
  if (!/^(?:[a-f0-9]+|main|v?\d+(?:\.\d+)+)$/i.test(ref)) {
    while (parts.length > 1 && /^[\w.-]+$/.test(parts[0]) &&
           ![".", ".."].includes(parts[0]) && !existsSync(resolve(root, parts[0]))) {
      parts.shift();
    }
  }
  const source = parts.join("/");
  if (!contained(root, source)) fail(`Missing research source: ${source}`);
}
const assets = new Set([...attributes("src"), ...attributes("href")].filter((value) => value.includes("/_next/")));
// Likewise, an export referencing no _next assets at all is a broken
// export, not a verified one with "0 assets".
if (assets.size === 0) fail("Export references no _next assets");
for (const asset of assets) {
  const local = asset.slice(asset.indexOf("/_next/") + "/_next/".length);
  if (!contained(resolve(out, "_next"), local)) fail(`Missing exported asset: ${asset}`);
}
const files = { "index.html": html };
for (const [name, source, marker] of [
  ["mission.md", "docs/contributing/agent-workflows/MISSION.md", "mission-version:"],
  ["skill.md", "docs/contributing/agent-workflows/claude/proximity-prize/SKILL.md", "bootstrap-version:"],
  ["codex.md", "docs/contributing/agent-workflows/codex/AGENTS.md", "bootstrap-version:"],
]) {
  const value = readFileSync(resolve(out, name), "utf8");
  if (value !== readFileSync(resolve(root, source), "utf8") || !value.includes(marker)) fail(`Stale onboarding file: ${name}`);
  if (/deltastar\.computer|lalalune\/ArkLib/.test(value)) fail(`Obsolete onboarding destination: ${name}`);
  files[name] = value;
}
const manifest = { commit: research.sourceCommit, files: Object.fromEntries(Object.entries(files).map(([name, value]) => [name, createHash("sha256").update(value).digest("hex")])) };
writeFileSync(resolve(out, "deployment.json"), JSON.stringify(manifest, null, 2) + "\n");
console.log(`Static export verified: ${assets.size} assets, ${research.records.length} research rows, source links, anchors, and onboarding files.`);
