// A deploy is complete only when the production URL serves this artifact.
import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";
// JSON.parse keeps the last duplicate key silently, so a manifest
// carrying two `commit` values (or two hashes for one file) would verify
// production against whichever happened to come last. Scan the raw text
// for duplicate object keys -- tracking strings, so braces or quotes
// inside a value are not mistaken for structure -- and refuse them.
function parseManifest(text) {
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
            `Invalid deployment manifest: duplicate key ${JSON.stringify(key)}; `
            + "rebuild the site to regenerate out/deployment.json.");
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
const expected = parseManifest(readFileSync(new URL("../out/deployment.json", import.meta.url), "utf8"));
// The manifest is the readback contract: verify-export.mjs records exactly
// the production HTML and the three onboarding files. Anything else (an
// empty or partial manifest above all) must fail here, before any fetch,
// instead of verifying whatever subset it happens to list -- an empty
// `files` object would otherwise pass without contacting production at all.
const EXPECTED_FILES = ["index.html", "mission.md", "skill.md", "codex.md"];
const manifestFiles = expected?.files;
if (typeof expected?.commit !== "string" || !expected.commit
    || !manifestFiles || typeof manifestFiles !== "object" || Array.isArray(manifestFiles)
    || Object.keys(manifestFiles).sort().join("\n") !== [...EXPECTED_FILES].sort().join("\n")
    || EXPECTED_FILES.some((name) => !/^[0-9a-f]{64}$/.test(manifestFiles[name]))) {
  throw new Error(
    "Invalid deployment manifest: expected a commit and SHA-256 hashes for exactly "
    + `${EXPECTED_FILES.join(", ")}; rebuild the site to regenerate out/deployment.json.`);
}
// Validate the origin before the retry loop: an unparseable origin, a
// non-http(s) scheme, or a path/query the readback URLs below silently
// drop (new URL("/mission.md", origin) discards any path) was otherwise
// only discovered inside the loop, burning all 12 attempts with
// 10-second sleeps on a typo; extra arguments were ignored altogether.
if (process.argv.length > 3) {
  throw new Error("Usage: verify-live.mjs [origin] -- expected at most one origin argument.");
}
const origin = process.argv[2] ?? "https://proximityprize.pages.dev";
let originUrl;
try {
  originUrl = new URL(origin);
} catch {
  throw new Error(`Invalid origin: expected an http(s) origin such as https://proximityprize.pages.dev.`);
}
if (!/^https?:\/\/[^\s/?#\\@]+\/?$/i.test(origin)
    || !["http:", "https:"].includes(originUrl.protocol)
    || originUrl.pathname !== "/" || originUrl.search || originUrl.hash
    || originUrl.username || originUrl.password) {
  throw new Error(`Invalid origin: expected a bare http(s) origin with no path, query, or credentials.`);
}
for (let attempt = 0; attempt < 12; attempt++) {
  try {
    for (const [path, hash] of Object.entries(expected.files)) {
      const url = new URL(path === "index.html" ? "/" : `/${path}`, origin);
      url.searchParams.set("revision", expected.commit);
      const response = await fetch(url, { signal: AbortSignal.timeout(20000), cache: "no-store" });
      if (!response.ok) throw new Error(`${path}: HTTP ${response.status}`);
      const bytes = new Uint8Array(await response.arrayBuffer());
      if (createHash("sha256").update(bytes).digest("hex") !== hash) throw new Error(`${path}: deployed bytes differ`);
    }
    console.log(`Verified production HTML and onboarding files at ${origin} for ${expected.commit}`);
    process.exit(0);
  } catch (error) {
    console.log(`Readback ${attempt + 1}/12: ${error.message}`);
    if (attempt === 11) process.exit(1);
    await new Promise((resolve) => setTimeout(resolve, 10000));
  }
}
