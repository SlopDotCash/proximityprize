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
const ids = [...html.matchAll(/\bid="([^" ]+)"/g)].map((m) => m[1]);
if (new Set(ids).size !== ids.length) fail("Duplicate section IDs");
for (const [, id] of html.matchAll(/href="#([^" ]+)"/g)) if (!ids.includes(id)) fail(`Broken anchor ${id}`);
for (const [, rest] of html.replace(/<script[\s\S]*?<\/script>/g, "").matchAll(/https:\/\/github.com\/SlopDotCash\/proximityprize\/blob\/([^"< ]+)/g)) {
  // The ref need not be a lowercase-hex commit: a branch or tag name (main,
  // v1.2.3) or an uppercase-hex commit linked a missing source past the old
  // [a-f0-9]+ match. A branch name may itself contain slashes
  // (feature/foo/docs/plain.md), so the source path is whichever suffix of
  // the ref-and-path remainder exists inside the repository; if none does,
  // the linked source is missing.
  const parts = rest.split("/");
  const found = parts.some((_, index) => index > 0 && contained(root, parts.slice(index).join("/")));
  if (!found) fail(`Missing research source: ${parts.slice(1).join("/")}`);
}
const assets = new Set([...html.matchAll(/(?:src|href)="([^" ]*\/_next\/[^" ]+)"/g)].map((m) => m[1]));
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
