/* V26: first slider is horizontal coordinate, all others vary the family. */
(() => {
 const $=id=>document.getElementById(id), controls=Array.from(document.querySelectorAll('#visualization input'));
 const fmt=x=>Number(x.toPrecision(6)).toLocaleString('de-DE',{maximumSignificantDigits:6});
 const ink=['#78dce8','#ffcc66','#eb95c2'];
 const labels=JSON.parse($('chart').dataset.labels);
 const svg=(tag,attrs,content='')=>{
   const n=document.createElementNS('http://www.w3.org/2000/svg',tag);
   Object.entries(attrs).forEach(([k,v])=>n.setAttribute(k,v)); n.textContent=content; $('chart').append(n);
 };
const trWeight=b=>1/(1-b*b);
const trPlus=b=>1/(1-b);
const trMinus=b=>1/(1+b);
function trSeg(u,v,p=1,m=1,c=1){
 const U=p*trWeight(u),V=m*trWeight(v),W=U+V,B=U*u+V*v;
 const a=(p*trPlus(u)+m*trPlus(v))/c,b=(p*trMinus(u)+m*trMinus(v))/c;
 const beta=(a-b)/(a+b),D=2*Math.sqrt(a*b)/(a+b),H=2*a*b/(a+b);
 const left=U*(u-beta)**2/c,right=V*(v-beta)**2/c;
 return {U,V,W,B,a,b,beta,D,H,left,right};
}
 const compute=({
  weight: (x)=>[x*x,1-x*x,trWeight(x)],
  one_sub_sq_pos: (x)=>[1-x,1+x,(1-x)*(1+x)],
  weight_pos: (x)=>[1-x*x,trWeight(x),0],
  weight_ge_one: (x)=>[trWeight(x),1,trWeight(x)-1],
  sum_recip_eq: (x)=>[trPlus(x),trMinus(x),trPlus(x)+trMinus(x)],
  diff_recip_eq: (x)=>[trPlus(x),trMinus(x),trPlus(x)-trMinus(x)],
  weight_mul_one_sub_sq: (x)=>[trWeight(x),1-x*x,trWeight(x)*(1-x*x)],
  segLength: (x,m)=>[x,m,x+m],
  segTPlus: (x,v)=>[trPlus(x),trPlus(v),trSeg(x,v).a],
  segTMinus: (x,v)=>[trMinus(x),trMinus(v),trSeg(x,v).b],
  segW: (x,v,p,m)=>[trSeg(x,v,p,m).U,trSeg(x,v,p,m).V,trSeg(x,v,p,m).W],
  segWB: (x,v,p)=>[trSeg(x,v,p,1).U*x,trSeg(x,v,p,1).V*v,trSeg(x,v,p,1).B],
  segTHarmonic: (x,v)=>[trSeg(x,v).a,trSeg(x,v).b,trSeg(x,v).H],
  segBetaEff: (x,v)=>[trSeg(x,v).a-trSeg(x,v).b,trSeg(x,v).a+trSeg(x,v).b,trSeg(x,v).beta],
  segDEff: (x,v)=>[Math.sqrt(trSeg(x,v).a*trSeg(x,v).b),(trSeg(x,v).a+trSeg(x,v).b)/2,trSeg(x,v).D],
  segTPlus_add_segTMinus: (x,v,c)=>[trSeg(x,v,1,1,c).a,trSeg(x,v,1,1,c).b,2*trSeg(x,v).W/c],
  segTPlus_sub_segTMinus: (x,v,c)=>[2*x*trWeight(x)/c,2*v*trWeight(v)/c,(trSeg(x,v).a-trSeg(x,v).b)/c],
  segTPlus_pos: (x,p,c)=>[c*(1-x),p*trPlus(x)/c,trSeg(x,0,p,1,c).a],
  segTMinus_pos: (x,p,c)=>[c*(1+x),p*trMinus(x)/c,trSeg(x,0,p,1,c).b],
  segW_pos: (x,p,m)=>[p*trWeight(x),m,p*trWeight(x)+m],
  betaEff_eq_weighted_avg: (x,v)=>[0.5*(x+v),trSeg(x,v).beta,trSeg(x,v).B/trSeg(x,v).W],
  effective_unit_circle: (x,v)=>[trSeg(x,v).beta**2,trSeg(x,v).D**2,trSeg(x,v).beta**2+trSeg(x,v).D**2],
  segTHarmonic_eq_W_mul: (x,v)=>[trSeg(x,v).W,1-trSeg(x,v).beta**2,trSeg(x,v).H],
  harmonic_time_sub_rest_eq_variance: (x,v)=>[trSeg(x,v).left,trSeg(x,v).right,trSeg(x,v).H-2],
  harmonic_time_ge_rest: (x,v)=>[2,trSeg(x,v).H,trSeg(x,v).left+trSeg(x,v).right],
  harmonic_time_eq_rest_iff_const: (x,v)=>[x-trSeg(x,v).beta,v-trSeg(x,v).beta,trSeg(x,v).H-2],
  two_seg_zero_beta_eff_counterexample: (x,c)=>[2/c,trSeg(x,-x,1,1,c).H,trSeg(x,-x,1,1,c).H-2/c],
  distinct_profiles_same_traversal_times: (x,c)=>[trPlus(x)/c,trMinus(x)/c,trSeg(x,-x,1,1,c).a],
  intTPlus: (x,V,Z)=>[trPlus(x),Z*trPlus(V),trSeg(x,V,1,Z).a],
  intTMinus: (x,V,Z)=>[trMinus(x),Z*trMinus(V),trSeg(x,V,1,Z).b],
  intW: (x,V,Z)=>[1+Z,trSeg(x,V,1,Z).W,trSeg(x,V,1,Z).W-1-Z],
  intWB: (x,V,Z)=>[trSeg(x,V,1,Z).U*x,trSeg(x,V,1,Z).V*V,trSeg(x,V,1,Z).B],
  intTHarmonic: (x,V,Z)=>[trSeg(x,V,1,Z).a,trSeg(x,V,1,Z).b,trSeg(x,V,1,Z).H],
  intBetaEff: (x,V,Z)=>[x,V,trSeg(x,V,1,Z).beta],
  integrable_inv_sub: (x)=>[trPlus(x),2*trWeight(x),trMinus(x)],
  integrable_inv_add: (x)=>[trMinus(x),2*trWeight(x),trPlus(x)],
  integrable_weight_mul_beta: (x)=>[trWeight(x)*x,trWeight(x)*Math.abs(x),trWeight(x)],
  integrable_weight_mul_sq: (x)=>[x*x,trWeight(x)*x*x,trWeight(x)],
  intTPlus_add_intTMinus: (x,V,Z)=>[trSeg(x,V,1,Z).a,trSeg(x,V,1,Z).b,2*trSeg(x,V,1,Z).W],
  intTPlus_sub_intTMinus: (x,V,Z)=>[trSeg(x,V,1,Z).a,trSeg(x,V,1,Z).b,2*trSeg(x,V,1,Z).B],
  intW_pos: (x,V,Z)=>[trSeg(x,V,1,Z).U,trSeg(x,V,1,Z).V,trSeg(x,V,1,Z).W],
  integral_betaEff_eq_weighted_avg: (x,V,Z)=>[(x+Z*V)/(1+Z),trSeg(x,V,1,Z).B/trSeg(x,V,1,Z).W,trSeg(x,V,1,Z).beta-(x+Z*V)/(1+Z)],
  integral_harmonic_time_sub_rest_eq_variance: (x,V,Z)=>[trSeg(x,V,1,Z).left,trSeg(x,V,1,Z).right,trSeg(x,V,1,Z).H-1-Z],
  integral_harmonic_time_ge_rest: (x,V,Z)=>[trSeg(x,V,1,Z).H,1+Z,trSeg(x,V,1,Z).left+trSeg(x,V,1,Z).right],
  integral_harmonic_time_eq_rest_iff_ae_const: (x,V,Z)=>[(x-V)**2,trSeg(x,V,1,Z).right,trSeg(x,V,1,Z).left+trSeg(x,V,1,Z).right],
 })[$('chart').dataset.name];
 function draw(){
  const parameters=controls.map(el=>Number(el.value)),x=parameters[0];
  const calc=t=>compute(t,...parameters.slice(1));
  controls.forEach((c,i)=>c.nextElementSibling.textContent=fmt(parameters[i]));
  const first=controls[0], a=Number(first.min), b=Number(first.max);
  const discrete=first.step==='1', n=discrete?b-a:240;
  const samples=Array.from({length:n+1},(_,i)=>calc(a+i*(b-a)/n));
  const active=calc(x), all=samples.flat().concat(active);
  const lower=Math.min(0,...all),upper=Math.max(0,...all),span=upper-lower||1;
  const X=t=>86+480*(t-a)/(b-a),Y=t=>218-188*(t-lower)/span;
  $('chart').replaceChildren();
  for(let i=0;i<5;i++){
    const v=lower+i*span/4,y=Y(v);
    svg('line',{x1:86,x2:566,y1:y,y2:y,stroke:v===0?'#9aaabd':'#2e425b'});
    svg('text',{x:76,y:y+5,'text-anchor':'end',fill:'#e8edf7','font-size':14},fmt(v));
  }
  for(const t of [a,(a+b)/2,b]) svg('text',{x:X(t),y:243,fill:'#e8edf7','text-anchor':'middle'},fmt(t));
  svg('line',{x1:X(x),x2:X(x),y1:25,y2:222,stroke:'#e8edf7','stroke-dasharray':'4 4'});
  $('readings').replaceChildren();
  active.forEach((v,j)=>{
    if(discrete) samples.forEach((row,i)=>svg('circle',{cx:X(a+i),cy:Y(row[j]),r:5-j,fill:ink[j]}));
    else svg('polyline',{points:samples.map((r,i)=>(86+480*i/n)+','+Y(r[j])).join(' '),fill:'none',stroke:ink[j],'stroke-width':3,'stroke-dasharray':['none','9 5','3 5'][j]});
    svg('circle',{cx:X(x),cy:Y(v),r:8-2*j,stroke:ink[j],fill:'none','stroke-width':2});
    const p=document.createElement('div'); p.style.color=ink[j];p.textContent=labels[j]+' = '+fmt(v); $('readings').append(p);
  });
 }
 controls.forEach(c=>c.oninput=draw);
 $('reset').onclick=()=>{controls.forEach(c=>c.value=c.defaultValue);draw()};
 const steps=document.querySelectorAll('[data-step]');
 function show(i){
  $('counter').textContent=(i+1)+' / '+steps.length;
  steps.forEach((s,j)=>s.hidden=i!==j);
  $('prev').disabled=i===0;
  $('next').disabled=i===steps.length-1;
  $('prev').onclick=()=>show(i-1);
  $('next').onclick=()=>show(i+1);
 }
 show(0);
 draw();
})();
