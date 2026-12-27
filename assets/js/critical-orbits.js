(() => {
  const el = id => document.getElementById(id);
  const version = Number(el('profile').dataset.version);
  const field = (x,q) => (1+Math.exp(2*x)*(3*q-2))/(1+6*Math.exp(2*x));
  const dq = (x,q) => q*field(x,q)/(1-q+field(x,q));
  const rows = [];
  if (version === 32) {
    for (let i=0;i<=500;i++) {
      const w=i/10000;
      rows.push({x:w,a:5*w*w,b:2*w*w});
    }
  } else {
    // x = log b, outward from the asymptotic inner profile.
    let q=2/3-Math.exp(-16)/9;
    const h=-0.002;
    for (let i=0;i<=8000;i++) {
      const x=8+i*h, f=field(x,q), s=2*(1-q)*(1-2*q)-f;
      if (x<=2) {
        const a = version===35 ? s : q;
        const b = version===35 ? 0 : version===34 ? .5 : 2/3;
        rows.push({x,a,b,q,f,s,R:2.7124744254*q/Math.exp(x)});
      }
      const k1=dq(x,q),k2=dq(x+h/2,q+h*k1/2),k3=dq(x+h/2,q+h*k2/2),k4=dq(x+h,q+h*k3);
      q+=h*(k1+2*k2+2*k3+k4)/6;
    }
    rows.reverse();
    if (version>=34) {
      // Refine the selected grid cell by bisection and a fractional RK4 step.
      const residual = r=>version===34 ? r.q-.5 : r.s;
      const i=rows.findIndex((r,j)=>j>0 && residual(r)*residual(rows[j-1])<=0);
      if (i<1) throw Error('Missing orbit bracket');
      const left=rows[i-1];
      let lo=left.x, hi=rows[i].x, root;
      for(let j=0;j<40;j++) {
        const x=(lo+hi)/2, h=x-left.x, q0=left.q;
        const a=dq(left.x,q0), b=dq(left.x+h/2,q0+h*a/2);
        const c=dq(left.x+h/2,q0+h*b/2), d=dq(x,q0+h*c);
        const q=q0+h*(a+2*b+2*c+d)/6;
        const f=field(x,q), s=2*(1-q)*(1-2*q)-f;
        root={x,q,f,s,R:2.7124744254*q/Math.exp(x),a:version===34?q:s,b:left.b,root:true};
        if(residual(root)*residual(left)>0) lo=x;
        else hi=x;
      }
      rows.splice(i,0,root);
    }
  }
  const X=i=>52+548*(rows[i].x-rows[0].x)/(rows[rows.length-1].x-rows[0].x);
  const bottom=version===35 ? -.4 : 0;
  const top=version===32 ? .0125 : version===35 ? 1 : .7;
  const Y=v=>218-188*(v-bottom)/(top-bottom);
  for (const k of ['a','b']) {
    el('line-'+k).setAttribute('points',rows.map((r,i)=>X(i)+','+Y(r[k])).join(' '));
  }
  const slider=el('position');
  slider.max=rows.length-1;
  const fmt=v=>v!==0 && Math.abs(v)<1e-12 ? v.toExponential(2) : v.toLocaleString('de-DE',{maximumSignificantDigits:7});
  function show() {
    const i=Number(slider.value),r=rows[i];
    el('marker').setAttribute('cx',X(i));
    el('marker').setAttribute('cy',Y(r.a));
    el('cursor').setAttribute('x1',X(i));
    el('cursor').setAttribute('x2',X(i));
    const data = version===32 ? [['w',r.x],['5w²',r.a],['2w²',r.b],['Differenz',r.a-r.b]]
      : [['log b',r.x],['q',r.q],['R/μ',r.R],version===33 ? ['1−q',1-r.q] :
        version===34 ? ['4q−2',4*r.q-2] : ['S',r.s]];
    el('values').textContent=data.map(([k,v])=>k+' = '+fmt(v)).join('  ·  ');
    el('interpretation').textContent=r.root ? (version===34 ? 'Instabile Lichtbahn bei q = 1/2.' : 'Marginal stabile Kreisbahn bei S = 0.') : version===32 ? (r.x ? 'Der quadratische Abstand beträgt 3w².' : 'Beide Entwicklungen fallen im Grenzwert zusammen.') :
      version===33 ? 'Die Ableitung dR/ds bleibt oberhalb von 1/3.' :
      version===34 ? (r.q<.5 ? 'Außerhalb der Lichtbahn.' : 'Auf der zentralen Seite der Lichtbahn.') :
      r.q>=.5 ? 'Hier gibt es keine zeitartige Kreisbahn.' : r.s>0 ? 'Radial stabile Kreisbahn.' : 'Radial instabile Kreisbahn.';
  }
  function focusPoint(){
    const target = version===32 ? .02 : version===33 ? 0 : .5;
    const dist = r=>Math.abs(version===35 ? r.s : (version===34 ? r.q : r.x)-target);
    slider.value=rows.reduce((best,r,i)=>dist(r)<dist(rows[best]) ? i : best,0);
    show();
  }
  slider.oninput=show;
  el('focus-point').onclick=focusPoint;
  focusPoint();
})();
