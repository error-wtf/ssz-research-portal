/* Shared controls for individually authored proof pages. Content and visualisation stay page-specific. */
(function () {
  function initPlayer() {
    const root = document.querySelector('.proof-player');
    if (!root) return;
    const steps = [...root.querySelectorAll('.step')];
    if (!steps.length) return;
    const slider = document.getElementById('step-slider');
    const count = document.getElementById('step-count');
    const play = document.getElementById('play');
    const speed = document.getElementById('speed');
    let index = 0;
    let timer = null;
    if (slider) slider.max = String(steps.length - 1);
    function render() {
      steps.forEach((step, i) => step.classList.toggle('active', i === index));
      if (slider) slider.value = String(index);
      if (count) count.textContent = `Schritt ${index + 1}/${steps.length}`;
      root.dispatchEvent(new CustomEvent('proofstep', {detail: {index, step: steps[index]}}));
    }
    function stop() {
      if (timer) { clearInterval(timer); timer = null; }
      if (play) play.textContent = 'Automatisch ▶';
    }
    function start() {
      if (timer) { stop(); return; }
      if (play) play.textContent = 'Pause ⏸';
      timer = setInterval(() => {
        if (index >= steps.length - 1) { stop(); return; }
        index += 1; render();
      }, Number(speed ? speed.value : 1800));
    }
    function go(next) { stop(); index = Math.max(0, Math.min(steps.length - 1, next)); render(); }
    const bind = (id, fn) => { const el = document.getElementById(id); if (el) el.onclick = fn; };
    bind('prev', () => go(index - 1));
    bind('next', () => go(index + 1));
    bind('reset', () => go(0));
    bind('play', start);
    bind('fullscreen', async () => {
      if (document.fullscreenElement) await document.exitFullscreen();
      else if (root.requestFullscreen) await root.requestFullscreen();
    });
    if (slider) slider.oninput = () => go(Number(slider.value));
    root.addEventListener('keydown', event => {
      if (event.key === 'ArrowRight') { event.preventDefault(); go(index + 1); }
      if (event.key === 'ArrowLeft') { event.preventDefault(); go(index - 1); }
    });
    render();
  }
  if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', initPlayer);
  else initPlayer();
})();
