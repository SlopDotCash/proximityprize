// A deploy is complete only when the production URL serves this artifact.
import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";
const expected = JSON.parse(readFileSync(new URL("../out/deployment.json", import.meta.url), "utf8"));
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
// The four verified files are the static HTML and three onboarding
// documents: a response far beyond their size is not this artifact, and
// buffering it whole before hashing would let a broken or hostile origin
// exhaust memory instead of failing the readback. Hash as the body
// streams, under a generous cap, like the sibling Bull readers.
const MAX_RESPONSE_BYTES = 8 * 1024 * 1024;
async function responseHash(path, response) {
  // A redirect off the origin being verified proves some other host
  // serves these bytes, not that this deploy reached production.
  if (response.url && new URL(response.url).origin !== originUrl.origin) {
    throw new Error(`${path}: redirected outside ${originUrl.origin}`);
  }
  if (!response.body) throw new Error(`${path}: no response body`);
  const reader = response.body.getReader();
  const digest = createHash("sha256");
  let size = 0;
  let emptyChunks = 0;
  try {
    for (;;) {
      const { value, done } = await reader.read();
      if (done) break;
      size += value.byteLength;
      // Empty chunks add no bytes, so bound their count too: otherwise a
      // body of endless empty chunks spins without reaching the byte cap.
      if (size > MAX_RESPONSE_BYTES
          || (value.byteLength === 0 && ++emptyChunks > MAX_RESPONSE_BYTES)) {
        throw new Error(`${path}: response exceeds ${MAX_RESPONSE_BYTES} bytes`);
      }
      if (value.byteLength > 0) digest.update(value);
    }
  } finally {
    await reader.cancel().catch(() => {});
  }
  return digest.digest("hex");
}
for (let attempt = 0; attempt < 12; attempt++) {
  try {
    for (const [path, hash] of Object.entries(expected.files)) {
      const url = new URL(path === "index.html" ? "/" : `/${path}`, origin);
      url.searchParams.set("revision", expected.commit);
      const response = await fetch(url, { signal: AbortSignal.timeout(20000), cache: "no-store" });
      if (!response.ok) throw new Error(`${path}: HTTP ${response.status}`);
      if (await responseHash(path, response) !== hash) throw new Error(`${path}: deployed bytes differ`);
    }
    console.log(`Verified production HTML and onboarding files at ${origin} for ${expected.commit}`);
    process.exit(0);
  } catch (error) {
    console.log(`Readback ${attempt + 1}/12: ${error.message}`);
    if (attempt === 11) process.exit(1);
    await new Promise((resolve) => setTimeout(resolve, 10000));
  }
}
