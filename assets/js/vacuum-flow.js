(() => {
  const el = id => document.getElementById(id);
  const jet = () => {
    const w = Number(el('jet-w').value);
    el('jet-a').value = 5*w*w;
    el('jet-i').value = 2*w*w;
    el('jet-values').textContent = 'w = ' + w.toFixed(3) +
      ' · A (areal) = ' + (1-2*w+5*w*w).toFixed(6) +
      ' · A (isotropic) = ' + (1-2*w+2*w*w).toFixed(6) +
      ' · gap = ' + (3*w*w).toFixed(6);
  };
  function slope(t, q) {
    const z = Math.exp(2*t);
    return q*(1+z*(3*q-2))/(2-q+z*(4-3*q));
  }
  const points = [], h = -0.01;
  let q = 2/3 - Math.exp(-16)/9;
  for (let i=0; i<=3800; i++) {
    const t = 8+i*h;
    if (i%10 === 0) points.push({x:620-i*0.15, y:180-240*q, q});
    const a = slope(t,q), b = slope(t+h/2,q+h*a/2);
    const c = slope(t+h/2,q+h*b/2), d = slope(t+h,q+h*c);
    q += h*(a+2*b+2*c+d)/6;
  }
  el('flow-curve').setAttribute('points', points.map(p=>p.x+','+p.y).join(' '));
  const move = () => {
    const t = Number(el('flow-t').value);
    const p = points[Math.round((8-t)*10)];
    el('flow-dot').setAttribute('cx', p.x);
    el('flow-dot').setAttribute('cy', p.y);
    el('flow-values').textContent = 'log b = ' + t.toFixed(1) +
      ' · q = ' + p.q.toPrecision(7) + ' · dR/ds = ' + (1-p.q).toFixed(7) +
      ' · b/q² = ' + (Math.exp(t)/p.q**2).toFixed(8);
  };
  el('jet-w').oninput = jet;
  el('flow-t').oninput = move;
  jet();
  move();
})();
