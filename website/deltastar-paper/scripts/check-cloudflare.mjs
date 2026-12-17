// No arguments are defined; refuse them instead of silently dropping a
// mistyped flag and checking the configured account anyway.
if (process.argv.length > 2) {
  throw new Error("Usage: check-cloudflare.mjs -- expected no arguments.");
}
const token = process.env.CLOUDFLARE_API_TOKEN?.trim();
const account = process.env.CLOUDFLARE_ACCOUNT_ID?.trim();
// The workflow maps the PROXIMITYPRIZE_CLOUDFLARE_API_TOKEN secret and the
// PROXIMITYPRIZE_CLOUDFLARE_ACCOUNT_ID variable onto these environment
// variables; name the variables this script actually reads so a local caller
// who follows the error is not sent to set names nothing here looks at.
if (!token || !account) throw new Error("Set CLOUDFLARE_API_TOKEN and CLOUDFLARE_ACCOUNT_ID in the environment before deploying (in GitHub Actions they come from the PROXIMITYPRIZE_CLOUDFLARE_API_TOKEN secret and PROXIMITYPRIZE_CLOUDFLARE_ACCOUNT_ID variable).");
// Encode the account id as one path segment: an id containing "/" or
// ".." (a pasted URL fragment, say) otherwise rewrites the API path
// instead of naming an account in the configured project check.
const response = await fetch(`https://api.cloudflare.com/client/v4/accounts/${encodeURIComponent(account)}/pages/projects/proximityprize`, {
  headers: { Authorization: `Bearer ${token}` }, signal: AbortSignal.timeout(20000),
});
const body = await response.json();
if (!response.ok || !body.success || body.result?.production_branch !== "main" || body.result?.subdomain !== "proximityprize.pages.dev") {
  throw new Error("Cloudflare access or project mismatch: expected proximityprize.pages.dev with production branch main in the configured account.");
}
console.log("Confirmed proximityprize.pages.dev, production branch main.");
