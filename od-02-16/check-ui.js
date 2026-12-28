'use strict';
const fs=require('fs'),vm=require('vm'),assert=require('assert').strict;
const html=fs.readFileSync(__dirname+'/index.html','utf8'),dom={};
for(const [,id] of html.matchAll(/<[^>]*\sid="([^"]+)"[^>]*>/g)){
  assert(!dom[id]);dom[id]={dataset:{},setAttribute(k,v){this[k]=v}};
}
for(const id of ['access','budget']){
  const fragment=html.split('<select id="'+id+'">')[1].split('</select>')[0];
  dom[id].value=fragment.match(/value="(\d)" selected/)[1];
}
const ctx={document:{getElementById(id){assert(dom[id],id);return dom[id]}}};
vm.runInNewContext(html.match(/<script>([\s\S]*?)<\/script>/)[1],ctx);
assert.equal(dom.answer.dataset.kind,'yes');
assert.equal(dom.required.textContent,'3');
assert.equal(dom.outside.textContent,'2');
assert.equal(dom.more.onclick(),3);
assert.equal(dom.less.onclick(),2);
assert.equal(dom.ringAnswer.dataset.kind,'echo');
for(let d=0;d<=4;d++)for(let k=0;k<=4;k++){
  dom.access.value=d;dom.budget.value=k;
  const v=dom.access.onchange();
  assert.equal(v.yes,k>0&&d>k);
  assert.equal(dom.outside.textContent,d?String(k?Math.ceil(d/k):1):'—');
  assert.equal(dom.required.textContent,d?String(d):'—');
  assert.equal(dom.answer.dataset.kind,v.yes?'yes':'echo');
  assert.equal(dom.families.innerHTML.split('<span').length-1,[1,4,6,4,1][d]);
}
let steps=0;
for(let n=3;n<=5;n++){
  assert.equal(dom['n'+n].onclick(),2);
  assert.equal(dom.end.onclick(),2+n%2);
  for(let i=0;i<=2*n;i++){
    dom.pos.value=i;
    const r=dom.pos.oninput();
    assert.equal(r,i===2*n?2+n%2:i>=2?2:1);
    assert.equal(dom.chart.innerHTML.split('<line ').length-1,Math.floor(i/2));
    assert.equal(dom.chart.innerHTML.split('<circle ').length-1,n);
    assert.equal(dom.less.disabled,i===0);
    assert.equal(dom.more.disabled,i===2*n);steps++;
  }
}
assert.equal(ctx.solve([[0,0,1],[0,0,0]],[0]),null);
const oracle=JSON.parse(fs.readFileSync(__dirname+'/census.json','utf8')).binary_partial_tables;
let total=0;
for(const [key,n,p] of [['A',3,3],['B',4,2]]){
  const hist={};let passed=0;
  for(let j=0;j<3**(n*p);j++){
    let t=[],v=j;
    for(let i=0;i<n*p;i++){
      if(v%3!==2)t.push([Math.floor(i/p),i%p,v%3]);
      v=Math.floor(v/3);
    }
    const {code,r}=ctx.solve(t,Array.from({length:n},(_,i)=>i));
    const read=new Map();
    for(const [a,q,y] of t){
      assert(code[a]>=0 && code[a]<r);
      const slot=p*code[a]+q;
      if(read.has(slot))assert.equal(read.get(slot),y);
      read.set(slot,y);
    }
    hist[r]=(hist[r]||0)+1;
    if(ctx.unknown(t,3,2).yes)passed++;
    total++;
  }
  assert.deepEqual(hist,oracle[key].minimum_states);
  assert.equal(passed,oracle[key].any_three_of_four_k2);
}
console.log('Reader PASS: 25 boundary settings, '+steps+' steps, '+total+' tables with code checks and histogram comparison');
