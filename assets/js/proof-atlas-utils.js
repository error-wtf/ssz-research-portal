/* Shared pure helpers for the Proof Atlas pages: HTML escaping, URL and
   curated-path validation, and deep-link parsing.

   Loaded as a plain script in the browser (exposes window.PAUtils) and as a
   CommonJS module in Node (module.exports) so the security-relevant logic can
   be unit-tested without a DOM. */
(function (root, factory) {
  const utils = factory();
  if (typeof module !== "undefined" && module.exports) module.exports = utils;
  if (root) root.PAUtils = utils;
})(typeof globalThis !== "undefined" ? globalThis : this, function () {
  "use strict";

  const ESCAPE_MAP = { "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" };

  /* Escape every upstream-derived string before it enters innerHTML. */
  function esc(value) {
    return String(value ?? "").replace(/[&<>"']/g, (c) => ESCAPE_MAP[c]);
  }

  function isHexHash(value) {
    return typeof value === "string" && value.length > 0 && /^[0-9a-fA-F]+$/.test(value);
  }

  function isFullSha256(value) {
    return typeof value === "string" && /^[0-9a-fA-F]{64}$/.test(value);
  }

  /* External links: only http(s). https is always allowed; plain http only
     when the caller explicitly opts in via {allowHttp: true}. Anything else
     (javascript:, data:, relative, malformed) yields "". */
  function safeExternalUrl(value, options) {
    const allowHttp = Boolean(options && options.allowHttp);
    if (typeof value !== "string" || !value.trim()) return "";
    let url;
    try {
      url = new URL(value.trim());
    } catch (error) {
      return "";
    }
    if (url.protocol === "https:") return url.href;
    if (allowHttp && url.protocol === "http:") return url.href;
    return "";
  }

  /* Curated detail pages must be plain relative .html paths inside the portal:
     no scheme, no protocol-relative //, no leading /, no . or .. segments,
     no backslashes. Returns the validated path or "". */
  function safeCuratedPagePath(value) {
    if (typeof value !== "string") return "";
    const path = value.trim();
    if (!path || path.length > 200) return "";
    if (/^[a-zA-Z][a-zA-Z0-9+.-]*:/.test(path)) return ""; // any scheme, incl. javascript:
    if (path.includes("\\")) return "";
    if (path.startsWith("/")) return ""; // absolute or protocol-relative
    const segments = path.split("/");
    if (segments.some((segment) => segment === "" || segment === "." || segment === "..")) return "";
    if (!/^[A-Za-z0-9._~-]+(\/[A-Za-z0-9._~-]+)*\.html$/.test(path)) return "";
    return path;
  }

  function safeAnchor(value) {
    if (typeof value !== "string" || !value) return "";
    return /^[A-Za-z][A-Za-z0-9_-]*$/.test(value) ? value : "";
  }

  /* Curation record files must be plain .json files below data/proof-atlas/curation/. */
  function safeCurationRecordPath(value) {
    if (typeof value !== "string") return "";
    const path = value.trim();
    if (!/^data\/proof-atlas\/curation\/[A-Za-z0-9][A-Za-z0-9._-]*\.json$/.test(path)) return "";
    if (path.includes("..")) return "";
    return path;
  }

  /* Independent review evidence is a local Markdown file in the dedicated
     review directory. No URLs, absolute paths or parent segments are accepted. */
  function safeReviewEvidencePath(value) {
    if (typeof value !== "string") return "";
    const path = value.trim();
    if (!/^data\/proof-atlas\/review\/[A-Za-z0-9][A-Za-z0-9._-]*\.md$/.test(path)) return "";
    if (path.includes("..")) return "";
    return path;
  }

  /* Convert untrusted id-keyed JSON objects without assigning __proto__ (or
     other inherited names) on a normal JavaScript object. */
  function idKeyedMap(value) {
    const result = new Map();
    if (!value || typeof value !== "object" || Array.isArray(value)) return result;
    for (const [key, entry] of Object.entries(value)) result.set(key, entry);
    return result;
  }

  /* Deep links: the canonical form is "#id=<encoded>"; legacy bare
     "#<encoded>" links are still accepted. Returns the decoded declaration id
     or "" for empty/malformed hashes. */
  function parseDeepLink(hash) {
    let raw = typeof hash === "string" ? hash : "";
    if (raw.startsWith("#")) raw = raw.slice(1);
    if (!raw) return "";
    if (raw.startsWith("id=")) raw = raw.slice(3);
    if (!raw) return "";
    try {
      return decodeURIComponent(raw);
    } catch (error) {
      return "";
    }
  }

  function deepLinkHash(id) {
    return "#id=" + encodeURIComponent(String(id ?? ""));
  }

  return {
    esc,
    isHexHash,
    isFullSha256,
    safeExternalUrl,
    safeCuratedPagePath,
    safeAnchor,
    safeCurationRecordPath,
    safeReviewEvidencePath,
    idKeyedMap,
    parseDeepLink,
    deepLinkHash,
  };
});
