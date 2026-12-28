(() => {
  "use strict";
  const root = document.documentElement;
  const media = typeof window.matchMedia === "function" ? window.matchMedia("(prefers-color-scheme: dark)") : null;
  const readSaved = () => {
    try {
      const value = localStorage.getItem("ssz-theme");
      return value === "dark" || value === "light" ? value : null;
    } catch {
      return null;
    }
  };
  const writeSaved = theme => {
    try { localStorage.setItem("ssz-theme", theme); } catch { /* ignore blocked storage */ }
  };
  const initialTheme = () => {
    const saved = readSaved();
    if (saved) return saved;
    if (root.dataset.theme === "dark" || root.dataset.theme === "light") return root.dataset.theme;
    return media && media.matches ? "dark" : "light";
  };

  const applyRoot = theme => {
    const next = theme === "dark" ? "dark" : "light";
    root.dataset.theme = next;
    root.style.colorScheme = next;
    return next;
  };
  applyRoot(initialTheme());

  const syncEmbeddedThemes = () => document.querySelectorAll('iframe[src*="zeta_grid_map_animated"]').forEach(frame => {
    frame.contentWindow?.postMessage({type: "ssz-theme", theme: root.dataset.theme}, "*");
  });
  const syncButtons = () => document.querySelectorAll("[data-theme-toggle]").forEach(button => {
    const dark = root.dataset.theme === "dark";
    const label = dark ? "☀ Light" : "☾ Dark";
    const aria = dark ? "Switch to light theme" : "Switch to dark theme";
    if (button.textContent !== label) button.textContent = label;
    if (button.getAttribute("aria-pressed") !== String(dark)) button.setAttribute("aria-pressed", String(dark));
    if (button.getAttribute("aria-label") !== aria) button.setAttribute("aria-label", aria);
    if (button.title !== aria) button.title = aria;
  });
  const setTheme = (theme, persist = true) => {
    if (theme !== "dark" && theme !== "light") return;
    applyRoot(theme);
    if (persist) writeSaved(theme);
    window.dispatchEvent(new CustomEvent("ssz-theme-change", {detail: {theme}}));
    syncButtons();
    syncEmbeddedThemes();
  };
  const bind = () => {
    let foundNew = false;
    document.querySelectorAll("[data-theme-toggle]").forEach(button => {
      if (button.dataset.sszThemeBound === "true") return;
      button.dataset.sszThemeBound = "true";
      button.addEventListener("click", () => setTheme(root.dataset.theme === "dark" ? "light" : "dark", true));
      foundNew = true;
    });
    if (foundNew) syncButtons();
  };
  window.SSZTheme = Object.freeze({setTheme, getTheme: () => root.dataset.theme, bind});
  window.addEventListener("ssz-theme-change", syncButtons);
  window.addEventListener("storage", event => {
    if (event.key === "ssz-theme" && (event.newValue === "dark" || event.newValue === "light")) {
      setTheme(event.newValue, false);
    }
  });
  if (media) {
    const onSystemChange = event => { if (!readSaved()) setTheme(event.matches ? "dark" : "light", false); };
    if (typeof media.addEventListener === "function") media.addEventListener("change", onSystemChange);
    else if (typeof media.addListener === "function") media.addListener(onSystemChange);
  }
  document.querySelectorAll('iframe[src*="zeta_grid_map_animated"]').forEach(frame => frame.addEventListener("load", syncEmbeddedThemes, {once: true}));
  if (document.readyState === "loading") document.addEventListener("DOMContentLoaded", () => { bind(); syncButtons(); }, {once: true});
  else { bind(); syncButtons(); }
  new MutationObserver(mutations => {
    for (const m of mutations) {
      if (m.addedNodes && m.addedNodes.length > 0) { bind(); break; }
    }
  }).observe(document.documentElement, {childList: true, subtree: true});
})();
