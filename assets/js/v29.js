(() => {
  const slider = document.querySelector('#power29');
  const fmt = n => n.toLocaleString('de-DE', {minimumFractionDigits: 4, maximumFractionDigits: 4});
  function display() {
    const a = slider.valueAsNumber / 300;
    const label = a === 2/3 ? '2/3' : fmt(a);
    slider.setAttribute('aria-valuetext', label);
    document.querySelector('#cost29').textContent =
      'a = ' + label + ' · quadratisch ' + fmt(a*a) + ' · quartisch ' + fmt(a**4/(2*a-1));
  }
  slider.addEventListener('input', display);
  for (const [id, value] of [['opt29', 200], ['old29', 300]]) {
    document.getElementById(id).addEventListener('click', () => {
      slider.value = value;
      display();
    });
  }
  display();
})();
