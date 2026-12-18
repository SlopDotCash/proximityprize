// Publishes the canonical agent onboarding files from docs/contributing/agent-workflows to the
// site's public/ dir so they're served at the domain root:
//   proximityprize.pages.dev/mission.md   (the always-latest mission)
//   proximityprize.pages.dev/skill.md     (Claude Code skill bootstrap)
//   proximityprize.pages.dev/codex.md     (Codex bootstrap)
// Runs automatically before `dev` and `build` (npm pre* hooks). Generated files
// are committed; /docs/contributing/agent-workflows/* stays the only edited copy.
//
// A symlinked or hard-linked source (or symlinked ancestor directory above
// it) would publish whatever it points at, and a symlinked or hard-linked
// destination (or a symlinked public/) would overwrite a file outside the
// generated set, so all of those are refused instead of followed. Every source and destination is
// validated, and every source read, before any file is written, so a refusal
// or a missing/unreadable source publishes nothing (public/ never holds a mix
// of old and new copies).
import {
  closeSync, constants, fstatSync, ftruncateSync, lstatSync, mkdirSync,
  openSync, readFileSync, writeFileSync,
} from "node:fs";
import { fileURLToPath } from "node:url";
import { dirname, resolve } from "node:path";

const here = dirname(fileURLToPath(import.meta.url));
const repoRoot = resolve(here, "../../.."); // website/deltastar-paper/scripts -> repo root
const pub = resolve(here, "..", "public");

function lstatOrNull(path) {
  try {
    return lstatSync(path);
  } catch (error) {
    if (error.code === "ENOENT") return null;
    throw error;
  }
}

const pubStat = lstatOrNull(pub);
if (pubStat && (pubStat.isSymbolicLink() || !pubStat.isDirectory())) {
  throw new Error(`copy-mine: refusing to publish through ${pub}: not a real directory`);
}
mkdirSync(pub, { recursive: true });

const files = [
  ["docs/contributing/agent-workflows/MISSION.md", "mission.md"],
  ["docs/contributing/agent-workflows/claude/proximity-prize/SKILL.md", "skill.md"],
  ["docs/contributing/agent-workflows/codex/AGENTS.md", "codex.md"],
];

// lstat only inspects the final component, so each ancestor directory
// between the repo root and the source must be checked on its own: a
// symlinked agent-workflows/ (committable in git, like a symlinked file)
// would otherwise redirect the read outside the canonical tree.
function requireCanonicalSource(src) {
  const parts = src.split("/");
  let current = repoRoot;
  for (const part of parts.slice(0, -1)) {
    current = resolve(current, part);
    const stat = lstatOrNull(current);
    if (!stat || stat.isSymbolicLink() || !stat.isDirectory()) {
      throw new Error(`copy-mine: refusing to publish ${src}: not a real directory path`);
    }
  }
  const srcPath = resolve(repoRoot, src);
  const srcStat = lstatOrNull(srcPath);
  if (!srcStat || srcStat.isSymbolicLink() || !srcStat.isFile() || srcStat.nlink > 1) {
    // A hard link has no target to lstat: the canonical path itself is a
    // second name for a file outside the canonical tree, so publishing it
    // publishes that file, exactly as a symlinked source would. The
    // destination side already refuses hard links for the mirror reason.
    throw new Error(`copy-mine: refusing to publish ${src}: not a regular file`);
  }
  return srcPath;
}

const plan = files.map(([src, dst]) => {
  const srcPath = requireCanonicalSource(src);
  const dstPath = resolve(pub, dst);
  const dstStat = lstatOrNull(dstPath);
  if (dstStat && (dstStat.isSymbolicLink() || !dstStat.isFile() || dstStat.nlink > 1)) {
    throw new Error(`copy-mine: refusing to overwrite public/${dst}: linked file`);
  }
  return [src, dst, srcPath, dstPath, Boolean(dstStat)];
});

// Read every source before publishing any of them: a missing or unreadable
// onboarding file must not leave public/ holding a mix of old and new copies.
// O_NOFOLLOW closes the check-to-open race on the source end.
const contents = plan.map(([src, , srcPath]) => {
  const srcFd = openSync(srcPath, constants.O_RDONLY | constants.O_NOFOLLOW);
  try {
    // Re-check the link count on the open file, like the destinations
    // below: O_NOFOLLOW closes the symlink race, not a hard link swapped
    // in after the lstat above.
    const opened = fstatSync(srcFd);
    if (!opened.isFile() || opened.nlink > 1) {
      throw new Error(`copy-mine: refusing to publish ${src}: not a regular file`);
    }
    return readFileSync(srcFd);
  } finally {
    closeSync(srcFd);
  }
});

// Open (and re-validate) every destination before truncating any of them:
// writability was otherwise discovered file by file, so an unwritable
// later destination left public/ holding a mix of old and new copies.
// O_NOFOLLOW closes the check-to-open race on the destination too; each
// file is truncated only after its link count is re-checked on the open
// file. Open existing paths first so an unwritable one leaves no
// placeholders for destinations that did not exist.
const destinations = new Map();
try {
  const order = [...plan].sort((a, b) => Number(b[4]) - Number(a[4]));
  for (const [, dst, , dstPath, exists] of order) {
    const dstFd = openSync(
      dstPath,
      constants.O_WRONLY | constants.O_NOFOLLOW |
        (exists ? 0 : constants.O_CREAT | constants.O_EXCL),
      0o644,
    );
    destinations.set(dst, dstFd);
    const opened = fstatSync(dstFd);
    if (!opened.isFile() || opened.nlink > 1) {
      throw new Error(`copy-mine: refusing to overwrite public/${dst}: linked file`);
    }
  }
  plan.forEach(([src, dst], index) => {
    ftruncateSync(destinations.get(dst), 0);
    writeFileSync(destinations.get(dst), contents[index]);
    console.log(`copy-mine: ${src} -> public/${dst}`);
  });
} finally {
  for (const dstFd of destinations.values()) closeSync(dstFd);
}
