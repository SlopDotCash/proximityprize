const token = process.env.CLOUDFLARE_API_TOKEN?.trim();
const account = process.env.CLOUDFLARE_ACCOUNT_ID?.trim();
// The workflow maps the PROXIMITYPRIZE_CLOUDFLARE_API_TOKEN secret and the
// PROXIMITYPRIZE_CLOUDFLARE_ACCOUNT_ID variable onto these environment
// variables; name the variables this script actually reads so a local caller
// who follows the error is not sent to set names nothing here looks at.
if (!token || !account) throw new Error("Set CLOUDFLARE_API_TOKEN and CLOUDFLARE_ACCOUNT_ID in the environment before deploying (in GitHub Actions they come from the PROXIMITYPRIZE_CLOUDFLARE_API_TOKEN secret and PROXIMITYPRIZE_CLOUDFLARE_ACCOUNT_ID variable).");
// The account id is interpolated into the request URL path and the token
// into the Authorization header. A value carrying URL punctuation or
// whitespace (a pasted dashboard URL, two values pasted as one) silently
// retargeted the request at a different path -- `a/pages/projects/other?x=`
// checks a different project than the one named below -- or produced a
// malformed header, instead of naming the bad configuration. Account ids
// and API tokens are single unspaced tokens; refuse anything else before
// any request is made.
if (!/^[A-Za-z0-9_-]+$/.test(account) || /\s/.test(token)) {
  throw new Error("CLOUDFLARE_ACCOUNT_ID must be a single account id and CLOUDFLARE_API_TOKEN a single token, with no spaces or URL punctuation; check the configured values before deploying.");
}
const response = await fetch(`https://api.cloudflare.com/client/v4/accounts/${account}/pages/projects/proximityprize`, {
  headers: { Authorization: `Bearer ${token}` }, signal: AbortSignal.timeout(20000),
});
const body = await response.json();
if (!response.ok || !body.success || body.result?.production_branch !== "main" || body.result?.subdomain !== "proximityprize.pages.dev") {
  throw new Error("Cloudflare access or project mismatch: expected proximityprize.pages.dev with production branch main in the configured account.");
}
console.log("Confirmed proximityprize.pages.dev, production branch main.");
