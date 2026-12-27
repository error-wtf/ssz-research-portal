(() => {
  const radius = document.querySelector('#radius27');
  function showOrbit() {
    const x = radius.valueAsNumber;
    const state = x < 1.88488501261 ? 'Stabiler innerer Ast'
      : x <= 2.13053951683 ? 'Keine zeitartige Kreisbahn'
      : x < 2.19986689698 ? 'Instabile zeitartige Kreisbahn' : 'Stabiler äußerer Ast';
    document.querySelector('#cursor27').setAttribute('d', 'M' + (x - 1.8) * 1500 + ' 0v36');
    document.querySelector('#orbit27').textContent = x.toFixed(5).replace('.', ',') + ' · ' + state;
  }
  radius.addEventListener('input', showOrbit);
  showOrbit();
})();
