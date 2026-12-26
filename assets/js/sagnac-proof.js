"use strict";
(()=>{
const $=id=>document.getElementById(id),keys=$('chart').dataset.series.split(','),steps=[...document.querySelectorAll('[data-step]')],fmt=x=>x.toLocaleString('de-DE',{maximumFractionDigits:6});
let cursor=0;
function values(b,L,c){
 const T=L/c,v=b*c,P=L/(c-v),M=L/(c+v),rad=1-b*b,d=Math.sqrt(rad),g=1/d,R=(1+b)/(1-b),a=Math.log(R)/2,q=Math.sqrt(R),ch=Math.cosh(a),sh=Math.sinh(a),tp=P/ch,tm=M/ch,prod=P*M,geom=Math.sqrt(prod);
 return {T,P,M,L,b,c,v,rad,d,g,R,a,q,ch,sh,tp,tm,prod,geom,cp:c-v,cm:c+v,catch:c*P-v*P,mirror:L/(c-(-v)),sameT:2*L/(2*c),back:c*T,twiceT:2*T,sq:b*b,normg:g*g*rad,restore:(Math.exp(2*a)-1)/(Math.exp(2*a)+1),plus:1+b,minus:1-b,margin:(1+b)*(1-b),nP:T/(1-b),nM:T/(1+b),linP:T*(1+b),linM:T*(1-b),fracM:M/T,geomN:geom/T,sum:P+M,arith:(P+M)/2,arithN:(P+M)/(2*T),gsq:g*g,double:2*a,exsq:Math.exp(a)**2,negexp:Math.exp(-a),qinv:1/q,reversible:q*Math.exp(-a),esum:q+1/q,numplus:(1+b)+(1-b),numminus:(1+b)-(1-b),ediff:q-1/q,th:Math.tanh(a),shared:T*ch,facP:T*ch*Math.exp(a),facM:T*ch*Math.exp(-a),properprod:tp*tm,gap:prod-tp*tm,properSum:tp+tm,properDiff:tp-tm,radar:c*(tp+tm)/2};
}
function draw(){
 const b=+$('beta').value/100,L=+$('length').value,c=+$('speed').value,scale=keys[1]==='twiceT',p=values(b,L,c),colors=['#78dce8','#ffca68','#fa94ca'];
 for(const [name,x] of Object.entries({beta:b,length:L,speed:c}))$(name+'Now').textContent=fmt(x);
 steps.forEach((s,i)=>{s.hidden=i!==cursor;s.querySelector('output').textContent=fmt(p[s.dataset.step]);});
 $('count').textContent=(cursor+1)+' / '+steps.length;
 $('prev').disabled=!cursor;$('next').disabled=cursor===steps.length-1;
 const data=Array.from({length:181},(_,i)=>scale?values(0,1+i*29/180,c):values((i-90)/100,L,c));
 const all=data.flatMap(t=>keys.map(k=>t[k])),lo=Math.min(0,...all),hi=Math.max(...all),y=v=>190-(v-lo)*170/(hi-lo),x=i=>66+i*2.35,pos=x(scale?(L-1)*180/29:b*100+90);
 let svg='<g fill="#c6d6ef" font-size="14">';
 for(const n of [lo,hi,(lo+hi)/2])svg+='<path stroke="#364763" d="M66 '+y(n)+'H489"/><text x="3" y="'+(y(n)+5)+'">'+fmt(+n.toPrecision(3))+'</text>';
 svg+='<text x="66" y="214">'+(scale?'1':'−0,9')+'</text><text x="263" y="214">'+(scale?'L':'β')+'</text><text x="455" y="214">'+(scale?'30':'0,9')+'</text><path stroke="white" opacity=".55" d="M'+pos+' 17V194"/></g>';
 keys.forEach((k,i)=>{svg+='<polyline stroke="'+colors[i]+'" stroke-width="2.6" fill="none" points="'+data.map((t,j)=>x(j)+','+y(t[k])).join(' ')+'"/><circle fill="'+colors[i]+'" cx="'+pos+'" cy="'+y(p[k])+'" r="'+(6-i)+'"/>';$(k+'-val').textContent=fmt(p[k]);});
 $('chart').innerHTML=svg;
}
$('next').onclick=()=>{cursor++;draw()};$('prev').onclick=()=>{cursor--;draw()};
$('reset').onclick=()=>{$('beta').value=60;$('length').value=12;$('speed').value=3;cursor=0;draw()};
document.querySelectorAll('input').forEach(n=>n.oninput=draw);draw();
})();

// Resolve the portal icon relative to the script on project Pages.
if (document.currentScript && !document.querySelector('link[rel~="icon"]')) {
  const icon = document.createElement('link');
  icon.rel = 'icon';
  icon.href = new URL('../../favicon.ico', document.currentScript.src).href;
  document.head.append(icon);
}
