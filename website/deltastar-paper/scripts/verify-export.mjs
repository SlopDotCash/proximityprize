import { existsSync } from "node:fs";
// Validate the actual static artifact, not just the Next compilation.
import { readFileSync, realpathSync, writeFileSync } from "node:fs";
import { isAbsolute, relative, resolve, sep } from "node:path";
import { createHash } from "node:crypto";
import { fileURLToPath } from "node:url";

const site = fileURLToPath(new URL("../", import.meta.url));
const root = resolve(site, "../..");
const out = resolve(site, "out");
const htmlBytes = readFileSync(resolve(out, "index.html"));
const html = htmlBytes.toString("utf8");
// JSON.parse keeps the last duplicate key silently, so a research.json
// carrying two `sourceCommit` values (or two `radius` values in one
// record) would verify -- and stamp the deployment manifest with --
// whichever happened to come last. Scan the raw text for duplicate
// object keys, tracking strings so braces or quotes inside a value are
// not mistaken for structure, and refuse them.
function parseResearch(text) {
  const parsed = JSON.parse(text);
  const stack = [];
  let i = 0;
  while (i < text.length) {
    const char = text[i];
    if (char === '"') {
      let j = i + 1;
      while (j < text.length && text[j] !== '"') {
        if (text[j] === "\\") j += 1;
        j += 1;
      }
      const top = stack[stack.length - 1];
      if (top?.expectKey) {
        const key = JSON.parse(text.slice(i, j + 1));
        if (top.keys.has(key)) {
          throw new Error(
            `research.json must not contain duplicate key ${JSON.stringify(key)}`);
        }
        top.keys.add(key);
        top.expectKey = false;
      }
      i = j + 1;
    } else if (char === "{") {
      stack.push({ keys: new Set(), expectKey: true });
      i += 1;
    } else if (char === "[") {
      stack.push({ keys: null, expectKey: false });
      i += 1;
    } else if (char === "}" || char === "]") {
      stack.pop();
      i += 1;
    } else if (char === ",") {
      const top = stack[stack.length - 1];
      if (top?.keys) top.expectKey = true;
      i += 1;
    } else {
      i += 1;
    }
  }
  return parsed;
}
const research = parseResearch(readFileSync(resolve(site, "data/research.json"), "utf8"));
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
// Read attributes only on opening tags. Skip each raw-text body before
// scanning the next tag so a quoted comment opener or a different closing
// tag inside a script cannot hide or invent later links.
const values = new Map([["id", []], ["src", []], ["href", []]]);
const tags = /<!--[\s\S]*?(?:-->|$)|<([a-z][\w:.-]*)(?=[\s/>])((?:[^>"']|"[^"]*"|'[^']*')*)>/gi;
for (let tag; (tag = tags.exec(html));) {
  if (!tag[1]) continue;
  const attrs = /\s+([^\s"'=<>/]+)(?:\s*=\s*(?:"([^"]*)"|'([^']*)'|([^\s"'=<>]+)))?/g;
  const seen = new Set();
  for (const attr of tag[2].matchAll(attrs)) {
    const key = attr[1].toLowerCase();
    if (!seen.has(key)) values.get(key)?.push(attr[2] ?? attr[3] ?? attr[4] ?? "");
    seen.add(key);
  }
  if (/^(script|style|title|textarea)$/i.test(tag[1])) {
    const close = new RegExp("</" + tag[1] + "\\s*>", "gi");
    close.lastIndex = tags.lastIndex;
    if (!close.exec(html)) break;
    tags.lastIndex = close.lastIndex;
  }
}
const attributes = (name) => values.get(name);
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
  // Check the URL the browser will load, not just a local file with
  // the same suffix. A query, fragment or another path may contain /_next/.
  const origin = "https://proximityprize.pages.dev";
  const url = URL.parse(asset, origin);
  if (!url || url.origin !== origin) fail(`External exported asset: ${asset}`);
  if (!url.pathname.startsWith("/_next/")) fail(`Missing exported asset: ${asset}`);
  const local = url.pathname.slice("/_next/".length);
  if (!contained(resolve(out, "_next"), local)) fail(`Missing exported asset: ${asset}`);
}
const files = { "index.html": htmlBytes };
for (const [name, source, marker] of [
  ["mission.md", "docs/contributing/agent-workflows/MISSION.md", "mission-version:"],
  ["skill.md", "docs/contributing/agent-workflows/claude/proximity-prize/SKILL.md", "bootstrap-version:"],
  ["codex.md", "docs/contributing/agent-workflows/codex/AGENTS.md", "bootstrap-version:"],
]) {
  const valueBytes = readFileSync(resolve(out, name));
  const value = valueBytes.toString("utf8");
  if (!valueBytes.equals(readFileSync(resolve(root, source))) || !value.includes(marker)) fail(`Stale onboarding file: ${name}`);
  if (/deltastar\.computer|lalalune\/ArkLib/.test(value)) fail(`Obsolete onboarding destination: ${name}`);
  files[name] = valueBytes;
}
const manifest = { commit: research.sourceCommit, files: Object.fromEntries(Object.entries(files).map(([name, value]) => [name, createHash("sha256").update(value).digest("hex")])) };
writeFileSync(resolve(out, "deployment.json"), JSON.stringify(manifest, null, 2) + "\n");
console.log(`Static export verified: ${assets.size} assets, ${research.records.length} research rows, source links, anchors, and onboarding files.`);
