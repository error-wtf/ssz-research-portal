'use strict';
{
  const slider = document.querySelector('#eta');
  function updateScale() {
    const n = Number(slider.value);
    const ratio = Math.exp(n-.25);
    document.querySelector('#ratio').value = Math.min(1,ratio);
    const result = n < .25 ? 'Geometric multiplier ' + (1/(1-ratio)).toFixed(3)
      : 'No finite geometric bound';
    document.querySelector('#bound').textContent =
      'η = ' + n.toFixed(2) + ' · ratio ' + ratio.toFixed(5) + ' · ' + result;
  }
  slider.addEventListener('input',updateScale);
  updateScale();
}
