'use strict';
{
  const select = document.querySelector('#case');
  const output = document.querySelector('#values');
  function showCase() {
    const row = document.querySelector('#runs tbody').rows[select.selectedIndex];
    const [L, light, impact, marginal, ratio] = Array.from(row.cells, c => c.textContent);
    output.replaceChildren();
    function line(text) {
      const item = document.createElement('p');
      item.textContent = text;
      output.append(item);
    }
    line(+L ? 'M / M★ ≈ ' + (2.7124744254 / Number(L)).toFixed(4) : 'Grenzmodell L = 0');
    for (const [label, value] of [['Lichtbahn', light], ['Marginale Bahn', marginal]]) {
      line(label + (value === '—' ? ' im Suchbereich nicht gefunden' : ' · R / μ = ' + value));
      if (value === '—') continue;
      const bar = document.createElement('meter');
      bar.max = 7;
      bar.value = Number(value);
      bar.setAttribute('aria-label', label + ' in Einheiten von μ');
      bar.style.cssText = 'width:100%;height:1.6rem';
      output.append(bar);
    }
    if (light !== '—') line('Stoßparameter / μ = ' + impact + ' · Λ / Ω = ' + ratio);
  }
  select.addEventListener('change', showCase);
  showCase();
}
