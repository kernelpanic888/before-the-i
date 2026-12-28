const en=document.documentElement.lang==='en', groups=[...document.querySelectorAll('fieldset')],rows=[...document.querySelectorAll('tbody tr')];
function show(){
 const [skip,bits]=groups.map(g=>Number(g.querySelector('[aria-pressed=true]').value));
 rows.forEach((row,i)=>row.classList.toggle('off',i===skip));
 const names=rows.filter((_,i)=>i!==skip).map(r=>r.cells[0].textContent).join(', ');
 document.querySelector('output').textContent=names+' · '+(bits===1?(en?'Three different pairs, two internal states. At least one distinction must leave an external trace.':'Три разные пары, два внутренних состояния. Хотя бы одно различие должно оставить внешний след.'):(en?'Four internal states can encode all three pairs. An external trace is possible, but the table no longer requires one.':'Четырёх внутренних состояний хватит для трёх пар. Внешний след возможен, но таблица уже не требует его.'));
}
groups.forEach(g=>g.onclick=e=>{if(e.target.tagName!=='BUTTON')return;g.querySelectorAll('button').forEach(b=>b.setAttribute('aria-pressed',String(b===e.target)));show()});show();
const links=[...document.querySelectorAll('aside a')];
function mark(){let i=[...document.querySelectorAll('section')].filter(s=>s.getBoundingClientRect().top<innerHeight*.4).length-1;links.forEach((a,j)=>a.classList.toggle('active',j===i))}
addEventListener('scroll',mark,{passive:true});mark();
