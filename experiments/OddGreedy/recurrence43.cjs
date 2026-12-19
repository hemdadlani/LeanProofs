'use strict'
const gcd=(x,y)=>y?gcd(y,x%y):x
const assert=require('node:assert/strict')
function init(B){
 const E=[]
 for(let a=2;a<=B;a++)for(let r=1;r<2*a;r++)
  if((a+r)%2 && gcd(a,r)===1)
   for(let g=1;g<=r/2;g+=2)if(r%g===0 && r/g<=B) E.push([a,r/g,g])
 const A=E.map(()=>[])
 for(let i=0;i<E.length;i++)for(let j=0;j<E.length;j++)if(E[i][1]===E[j][0])A[i].push(j)
 return {E,A}
}
function line({E,A}){
 const V=[],T=[],out=E.map(()=>[])
 for(let i=0;i<E.length;i++)for(let j of A[i]){
  out[i].push(V.length);V.push(E[i]);T.push(j)
 }
 return {E:V,A:T.map(j=>out[j])}
}
// Components of the quotient lift in topological order (iterative Kosaraju).
function scc(n,from,to){
 let A=new Int32Array(n),R=new Int32Array(n),nx=new Int32Array(from.length),rv=new Int32Array(from.length)
 for(let i=0;i<from.length;i++){
  nx[i]=A[from[i]];A[from[i]]=i+1;rv[i]=R[to[i]];R[to[i]]=i+1
 }
 const mark=new Int32Array(n),stack=[],order=[]
 for(let root=0;root<n;root++)if(!mark[root]&&A[root]){
  mark[root]=1;stack.push(root)
  while(stack.length){
   const u=stack[stack.length-1]
   if(!A[u])order.push(stack.pop())
   else {
    let t=A[u]-1;A[u]=nx[t]
    if(!mark[to[t]]){mark[to[t]]=1;stack.push(to[t])}
   }
  }
 }
 let comp=0
 mark.fill(0)
 while(order.length){
  let v=order.pop()
  if(mark[v])continue
  mark[v]=++comp;stack.push(v)
  while(stack.length){
   let u=stack.pop()
   for(let t=R[u]-1;t>=0;t=rv[t]-1)if(!mark[from[t]]){
    mark[from[t]]=comp;stack.push(from[t])
   }
  }
 }
 return mark
}
function sieve(graph,M){
 let {E,A}=graph,H=M/2
 let from=[],to=[],pairs=[],ends=[]
 for(let i=0;i<E.length;i++){
  let [a,b,g]=E[i],r=g*b
  for(let j of A[i]){
   let [,c,h]=E[j],old=to.length
   for(let u=1;u<2*r;u+=2)if((a*u*u+g*h*c)%(2*r)===0)
    for(let q=u;q<M*r;q+=2*r){
     const s=(a*q*q+g*h*c)/r-q
     from.push(i*H+((q%M-1)/2))
     to.push(j*H+(((s%M+M)%M-1)/2))
    }
   if(to.length>old){pairs.push([i,j]);ends.push(to.length)}
  }
 }
 assert(from.length<2**31 && E.length*H<2**31)
 const comp=scc(E.length*H,from,to)
 let T=E.map(()=>[]),start=0,n=0
 for(let z=0;z<ends.length;z++){
  const [i,j]=pairs[z]
  for(let t=start;t<ends[z];t++)if(comp[from[t]]===comp[to[t]]){T[i].push(j);n++;break}
  start=ends[z]
 }
 // Verify a monotone integer rank on every transition by a separate
 // enumeration of denominator lifts. Every discarded arc must increase it.
 // This suffices even without trusting the SCC implementation.
 for(let i=0;i<E.length;i++){
  const [a,b,g]=E[i], r=b*g
  assert(a*(M*r+3)**2+86**2<Number.MAX_SAFE_INTEGER)
  for(let j of A[i]){
   const [mid,c,h]=E[j], discarded=!T[i].includes(j)
   assert.equal(mid,b)
   const step=2*r*a
   for(let d=3*a-r;d<3*a-r+step;d+=2*a){
    const v=d*((d+r)/a)
    if(v%g || (v/g+h*c)%(2*b)!==b)continue
    for(let D=d;D<d+H*step;D+=step){
     const q=(D+r)/a, e=D*q/g, s=(e+h*c)/b
     const u=i*H+(q%M-1)/2, w=j*H+(s%M-1)/2
     if(!(comp[u]>0 && comp[u]+Number(discarded)<=comp[w]))
      throw Error('invalid rank')
    }
   }
  }
 }
 graph.A=T
 return n
}
function run(B){
 let graph=init(B)
 for(let k=0;k<10;k++){
 let n=0
 for(let M of [2,6,10,14,22,26,18,16,34,38,46,50,54,98,32,58,62,74,82,86,94,106,118,122,42,66,70,78,110,...(k>=5?[242,338,250,162,128,578,722,1058,1250,1922,2048,1458,686,...(k>=7?[4802]:[])]:[])]){
  n=sieve(graph,M)

 }
 let {A,E}=graph,S=new Set(E.map((e,i)=>A[i].length?e.join(','):'').filter(Boolean))
 console.log(B,k,E.length,n,S.size)
 assert.equal(n,[2607,5193,6498,3820,1518,114,99,92,76,76][k]); if(k===9)break
 graph=line(graph)
 }
 return graph
}

// Read the cycles and compare their full edge labels up to rotation.
function canonical(path){
 return path.map((_,i)=>JSON.stringify(path.slice(i).concat(path.slice(0,i)))).sort()[0]
}
const words={"W":[8,11,16,13,16,11,8,13],"A":[19,20,29,20,19,34,25,34],"B":[16,19,32,29,26,23,34,29],"C":[23,24,25,36,23,30,37,30],"D":[27,32,37,24,35,36,37,40],"E":[16,23,40,19,32,29,40,17],"V":[8,11,16,13,22,23,16,17,32,13],"Z":[43,26],"F":[18,29,32,43,24,29,36,43],"J":[16,19,32,21,34,43,24,29]}
function label(n,i){
 let w=words[n],a=w[i%w.length],b=w[(i+1)%w.length]
 let g=(n==='E'&&a===40||n==='V'&&a===32||n==='Z'&&a===43)?3:1
 return [a,b,g]
}
const {A,E}=run(43)
const found=[],seen=new Set()
for(let i=0;i<E.length;i++)if(!seen.has(i)){
 let j=i,path=[]
 while(!seen.has(j)){
  seen.add(j);path.push(E[j])
  assert.equal(A[j].length,1)
  j=A[j][0]
 }
 assert.equal(j,i)
 found.push(canonical(path))
}
assert.deepEqual(found.sort(),Object.keys(words).map(n=>canonical(words[n].map((_,i)=>label(n,i)))).sort())
console.log('Verified all ranks and',found.length,'candidate cycles.')

