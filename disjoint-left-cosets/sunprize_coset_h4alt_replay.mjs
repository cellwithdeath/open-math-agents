// Independent JS: Cayley tables by cycle parity, additive cyclic factors; right-period criterion.
// No imports, external library, file read, optimizer, or access to the Python checker.
function ok(x,msg){if(!x)throw Error(msg);}
function sym(n){let o=[];function rec(p){if(p.length===n){o.push(p);return;}for(let j=0;j<n;j++)if(!p.includes(j))rec([...p,j]);}rec([]);return o;}
function even(p){let seen=new Set(),n=0;for(let i=0;i<p.length;i++)if(!seen.has(i)){n++;for(let j=i;!seen.has(j);j=p[j])seen.add(j);}return (p.length-n)%2===0;}
function table(perms){let ids=new Map(perms.map((p,i)=>[p.join(),i]));return perms.map(p=>perms.map(q=>ids.get(q.map(j=>p[j]).join())));}
let A=table(sym(5).filter(even)),S=table(sym(3)),N=12960;
// Use tuples throughout verification; final subgroup obtained as all right periods of its row.
function id(g){let [a,c,s,b,t]=g;return (((a*3+c)*6+s)*2+b)*6+t;}
function tup(x){let t=x%6;x=(x-t)/6;let b=x%2;x=(x-b)/2;let s=x%6;x=(x-s)/6;return [Math.floor(x/3),x%3,s,b,t];}
function mult(g,h){return [A[g[0]][h[0]],(g[1]+h[1])%3,S[g[2]][h[2]],(g[3]+h[3])%2,(g[4]+h[4])%6];}
function neg(g){return [A[g[0]].indexOf(0),(3-g[1])%3,S[g[2]].indexOf(0),g[3],(6-g[4])%6];}
let r=[[0,4,8],[37,50,54],[6,51,78],[36,75,108],[7,65,144]],b=[[37,51,65],[4,50,75],[3,54,108],[36,78,144],[6,7,8]];
let d=[[0,1],[2,3],[4,6],[7,10],[8,9]],t=[[0,6,8],[1,7,9],[2,4,10]];
function cross(a,b){return a.flatMap(l=>b.map(m=>l.flatMap(x=>m.map(y=>12*x+y))));}
let u=[...cross(b,d),...cross([[0,39]],t),[3,255,363,975,1083,1191]], v=[...cross(r,d),...cross([[39,3]],t)];let covered=new Set(u.flat()),rows=[];
for(let j=0;j<6;j++)for(let h of (j?u:v))rows.push(h.map(x=>6*x+j));
for(let x=0;x<N/6;x++)if(!covered.has(x))rows.push(Array.from({length:6},(_,j)=>6*x+j));
rows.push([39,363].map(x=>6*x),[975,1083,1191].map(x=>6*x));
let tally=new Uint8Array(N),gcd=(a,b)=>b?gcd(b,a%b):a,indices=[];
for(let row of rows){let X=new Set(row),ps=row.map(tup),a=neg(ps[0]),diff=ps.map(z=>mult(a,z));ok(X.size===row.length,'self-intersection');ok(diff.filter(h=>ps.every(z=>X.has(id(mult(z,h))))).length===row.length,'too few right periods for left coset');for(let i of row){ok(tally[i]++===0,'intersection');}indices.push(N/row.length);}
let missing=[];for(let i=0;i<N;i++)if(!tally[i])missing.push(i);let counts=new Map();for(let i=0;i<indices.length;i++)for(let j=0;j<i;j++){let g=gcd(indices[i],indices[j]);counts.set(g,(counts.get(g)||0)+1);}
ok(missing.join()==='1530'&&counts.size===1&&counts.get(2160)===2333880&&rows.length===2161,'bad totals');console.log(`PASS ${rows.length} cosets by right stabilizers; enumerated all ${counts.get(2160)} pair gcds, each 2160; missing only element ${tup(1530)}.`);
