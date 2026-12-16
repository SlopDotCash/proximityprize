"use client";

import { useEffect, useRef, useState } from "react";

/**
 * A shell command rendered as a click-to-copy block. Keeps the site static
 * (no runtime deps). The displayed text and the copied text are the same string.
 */
export function CopyCommand({ command }: { command: string }) {
  const [copied, setCopied] = useState(false);
  const timer = useRef<number | undefined>(undefined);
  // The clipboard answer can arrive after this block has left the page
  // (a slow permission prompt, then a navigation): flashing then would
  // set state on an unmounted component and arm a timer nobody clears,
  // and the fallback would append its textarea to a page this block is
  // no longer on. Only a mounted block answers a copy.
  const mounted = useRef(true);

  useEffect(() => {
    mounted.current = true;
    return () => {
      mounted.current = false;
      window.clearTimeout(timer.current);
    };
  }, []);

  function flash() {
    if (!mounted.current) return;
    setCopied(true);
    // The latest copy owns the feedback window: without cancelling the
    // previous timer, a second copy inside 1.5s is cut short when the
    // first copy's timer fires.
    window.clearTimeout(timer.current);
    timer.current = window.setTimeout(() => setCopied(false), 1500);
  }

  function fallback() {
    if (!mounted.current) return;
    const ta = document.createElement("textarea");
    try {
      ta.value = command;
      ta.style.position = "fixed";
      ta.style.top = "-9999px";
      ta.setAttribute("readonly", "");
      document.body.appendChild(ta);
      ta.select();
      if (document.execCommand("copy")) flash();
    } catch {
      /* clipboard unavailable — the command stays selectable for manual copy */
    } finally {
      // Remove the temporary textarea even when select/copy throws, or
      // every failed attempt leaves one behind in the document.
      ta.remove();
    }
  }

  function copy() {
    if (navigator.clipboard?.writeText) {
      navigator.clipboard.writeText(command).then(flash, fallback);
    } else {
      fallback();
    }
  }

  return (
    <button
      type="button"
      className="cmd"
      onClick={copy}
      aria-label={`Copy command: ${command}`}
    >
      <code>{command}</code>
      <span className="cmd-copy" aria-hidden>
        {copied ? "copied ✓" : "copy"}
      </span>
    </button>
  );
}
