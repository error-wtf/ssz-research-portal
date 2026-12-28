(() => {
  const radius = document.querySelector('#radius27');
  function showOrbit() {
    const x = radius.valueAsNumber;
    const state = x < 1.88488501261 ? 'Stable inner branch'
      : x <= 2.13053951683 ? 'No timelike circular orbit'
      : x < 2.19986689698 ? 'Unstable timelike circular orbit' : 'Stable outer branch';
    document.querySelector('#cursor27').setAttribute('d', 'M' + (x - 1.8) * 1500 + ' 0v36');
    document.querySelector('#orbit27').textContent = x.toFixed(5) + ' · ' + state;
  }
  radius.addEventListener('input', showOrbit);
  showOrbit();
})();
