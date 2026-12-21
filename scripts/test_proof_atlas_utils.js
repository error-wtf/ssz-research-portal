"use strict";
/* Regression tests for the shared Proof Atlas security helpers:
   escaping, external-URL validation, curated-path validation and deep links. */
const assert = require("node:assert/strict");
const U = require("../assets/js/proof-atlas-utils.js");

// --- esc(): every upstream string must be HTML-escaped ---
assert.equal(U.esc('<img src=x onerror="alert(1)">'), "&lt;img src=x onerror=&quot;alert(1)&quot;&gt;");
assert.equal(U.esc("a & b < c > d 'e' \"f\""), "a &amp; b &lt; c &gt; d &#39;e&#39; &quot;f&quot;");
assert.equal(U.esc(null), "");
assert.equal(U.esc(undefined), "");
assert.equal(U.esc(42), "42");
assert.equal(U.esc("plain"), "plain");

// --- safeExternalUrl(): only http(s), https by default ---
assert.equal(U.safeExternalUrl("https://github.com/error-wtf/beweise/blob/abc/x.lean#L1"),
  "https://github.com/error-wtf/beweise/blob/abc/x.lean#L1");
assert.equal(U.safeExternalUrl("javascript:alert(1)"), "");
assert.equal(U.safeExternalUrl("JaVaScRiPt:alert(1)"), "");
assert.equal(U.safeExternalUrl("data:text/html,<script>alert(1)</script>"), "");
assert.equal(U.safeExternalUrl("vbscript:msgbox(1)"), "");
assert.equal(U.safeExternalUrl("//evil.example/x"), "");
assert.equal(U.safeExternalUrl("/relative/path"), "");
assert.equal(U.safeExternalUrl("not a url"), "");
assert.equal(U.safeExternalUrl(""), "");
assert.equal(U.safeExternalUrl(null), "");
assert.equal(U.safeExternalUrl("http://example.com/x"), "", "plain http rejected by default");
assert.equal(U.safeExternalUrl("http://example.com/x", { allowHttp: true }), "http://example.com/x");
assert.equal(U.safeExternalUrl("ftp://example.com/x", { allowHttp: true }), "");

// --- safeCuratedPagePath(): only safe relative .html paths ---
assert.equal(U.safeCuratedPagePath("proofs/tick-unit-circle.html"), "proofs/tick-unit-circle.html");
assert.equal(U.safeCuratedPagePath("proofs/riemannhypothesis-of-elem-producer.html"),
  "proofs/riemannhypothesis-of-elem-producer.html");
assert.equal(U.safeCuratedPagePath("javascript:alert(1)"), "");
assert.equal(U.safeCuratedPagePath("https://evil.example/x.html"), "");
assert.equal(U.safeCuratedPagePath("//evil.example/x.html"), "");
assert.equal(U.safeCuratedPagePath("/absolute/x.html"), "");
assert.equal(U.safeCuratedPagePath("../outside.html"), "");
assert.equal(U.safeCuratedPagePath("proofs/../../outside.html"), "");
assert.equal(U.safeCuratedPagePath("proofs\\..\\outside.html"), "");
assert.equal(U.safeCuratedPagePath("proofs\\x.html"), "");
assert.equal(U.safeCuratedPagePath("proofs//x.html"), "");
assert.equal(U.safeCuratedPagePath("proofs/./x.html"), "");
assert.equal(U.safeCuratedPagePath("proofs/x.htm"), "", "non-.html rejected");
assert.equal(U.safeCuratedPagePath("proofs/x.html?query=1"), "");
assert.equal(U.safeCuratedPagePath("proofs/x.html#anchor"), "", "anchors are validated separately");
assert.equal(U.safeCuratedPagePath(""), "");
assert.equal(U.safeCuratedPagePath(null), "");

// --- safeAnchor() ---
assert.equal(U.safeAnchor("theorem-detail"), "theorem-detail");
assert.equal(U.safeAnchor("proof-player"), "proof-player");
assert.equal(U.safeAnchor("x\" onload=\"alert(1)"), "");
assert.equal(U.safeAnchor(""), "");
assert.equal(U.safeAnchor("../x"), "");

// --- safeCurationRecordPath() ---
assert.equal(U.safeCurationRecordPath("data/proof-atlas/curation/tick_unit_circle-47e99eaf1e.json"),
  "data/proof-atlas/curation/tick_unit_circle-47e99eaf1e.json");
assert.equal(U.safeCurationRecordPath("../secret.json"), "");
assert.equal(U.safeCurationRecordPath("data/proof-atlas/curation/../../secret.json"), "");
assert.equal(U.safeCurationRecordPath("https://evil.example/x.json"), "");
assert.equal(U.safeCurationRecordPath("data/proof-atlas/curation/x.txt"), "");
assert.equal(U.safeCurationRecordPath(""), "");

// --- hash helpers ---
assert.equal(U.isHexHash("6148e6e12aed0525"), true);
assert.equal(U.isHexHash(""), false);
assert.equal(U.isHexHash("not-hex!"), false);
assert.equal(U.isFullSha256("6148e6e12aed0525ef8bd9f709064293f53564a9d84bf32d54cd67892ab4de60"), true);
assert.equal(U.isFullSha256("6148e6e12aed0525"), false);

// --- deep links: canonical "#id=<enc>" plus legacy bare "#<enc>" ---
assert.equal(U.parseDeepLink("#id=tick_unit_circle-47e99eaf1e"), "tick_unit_circle-47e99eaf1e");
assert.equal(U.parseDeepLink("#tick_unit_circle-47e99eaf1e"), "tick_unit_circle-47e99eaf1e", "legacy bare link");
assert.equal(U.parseDeepLink("id=abc"), "abc");
assert.equal(U.parseDeepLink("abc"), "abc");
assert.equal(U.parseDeepLink("#id=a%20b"), "a b");
assert.equal(U.parseDeepLink("#"), "");
assert.equal(U.parseDeepLink(""), "");
assert.equal(U.parseDeepLink("#id="), "");
assert.equal(U.parseDeepLink(null), "");
assert.equal(U.parseDeepLink("#id=%E0%A4%A"), "", "malformed percent-encoding");
assert.equal(U.deepLinkHash("tick_unit_circle-47e99eaf1e"), "#id=tick_unit_circle-47e99eaf1e");
assert.equal(U.deepLinkHash("a b"), "#id=a%20b");
// round-trip: what selectTheorem writes is what init reads
assert.equal(U.parseDeepLink(U.deepLinkHash("x-y-123")), "x-y-123");

// --- id-keyed maps: __proto__ is data, never a cache prototype ---
const idPayload = JSON.parse('{"__proto__":{"polluted":"yes"},"safe":{"id":"safe"}}');
const idMap = U.idKeyedMap(idPayload);
assert.equal(idMap.get("__proto__").polluted, "yes");
assert.equal(idMap.get("safe").id, "safe");
assert.equal(idMap.has("toString"), false);
assert.equal({}.polluted, undefined, "cache construction polluted Object.prototype");
assert.equal(U.idKeyedMap(null).size, 0);

// --- review evidence: local, traversal-free Markdown below the review dir ---
assert.equal(U.safeReviewEvidencePath("data/proof-atlas/review/v27-four.md"),
  "data/proof-atlas/review/v27-four.md");
assert.equal(U.safeReviewEvidencePath("data/proof-atlas/review/../secret.md"), "");
assert.equal(U.safeReviewEvidencePath("https://evil.example/review.md"), "");
assert.equal(U.safeReviewEvidencePath("/absolute/review.md"), "");
assert.equal(U.safeReviewEvidencePath("data/proof-atlas/review/review.txt"), "");

console.log("OK: proof-atlas-utils security helpers behave as specified");
