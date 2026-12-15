// No arguments are defined; the check is configured only through the
// environment below. Refuse a stray argument (a mistyped flag, --help, or
// --dry-run) instead of silently ignoring it and running the live
// Cloudflare check anyway, which would report success for a command the
// caller never asked to execute.
if (process.argv.length > 2) {
  throw new Error("Usage: check-cloudflare.mjs -- no arguments are accepted; configure CLOUDFLARE_API_TOKEN and CLOUDFLARE_ACCOUNT_ID in the environment.");
}
const token = process.env.CLOUDFLARE_API_TOKEN?.trim();
const account = process.env.CLOUDFLARE_ACCOUNT_ID?.trim();
// The workflow maps the PROXIMITYPRIZE_CLOUDFLARE_API_TOKEN secret and the
// PROXIMITYPRIZE_CLOUDFLARE_ACCOUNT_ID variable onto these environment
// variables; name the variables this script actually reads so a local caller
// who follows the error is not sent to set names nothing here looks at.
if (!token || !account) throw new Error("Set CLOUDFLARE_API_TOKEN and CLOUDFLARE_ACCOUNT_ID in the environment before deploying (in GitHub Actions they come from the PROXIMITYPRIZE_CLOUDFLARE_API_TOKEN secret and PROXIMITYPRIZE_CLOUDFLARE_ACCOUNT_ID variable).");
const response = await fetch(`https://api.cloudflare.com/client/v4/accounts/${account}/pages/projects/proximityprize`, {
  headers: { Authorization: `Bearer ${token}` }, signal: AbortSignal.timeout(20000),
});
const body = await response.json();
if (!response.ok || !body.success || body.result?.production_branch !== "main" || body.result?.subdomain !== "proximityprize.pages.dev") {
  throw new Error("Cloudflare access or project mismatch: expected proximityprize.pages.dev with production branch main in the configured account.");
}
console.log("Confirmed proximityprize.pages.dev, production branch main.");
