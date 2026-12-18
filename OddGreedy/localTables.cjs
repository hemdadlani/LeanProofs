'use strict'
const assert=require('node:assert/strict')
const words={"W":[8,11,16,13,16,11,8,13],"A":[19,20,29,20,19,34,25,34],"B":[16,19,32,29,26,23,34,29],"C":[23,24,25,36,23,30,37,30],"D":[27,32,37,24,35,36,37,40],"E":[16,23,40,19,32,29,40,17],"V":[8,11,16,13,22,23,16,17,32,13],"Z":[43,26],"F":[18,29,32,43,24,29,36,43],"J":[16,19,32,21,34,43,24,29]}
function label(n,i){
 let w=words[n],a=w[i%w.length],b=w[(i+1)%w.length]
 let g=(n==='E'&&a===40||n==='V'&&a===32||n==='Z'&&a===43)?3:1
 return [a,b,g]
}
function primes(n){
 let P=new Set()
 for(let j=0;j<words[n].length;j++){
  let [a,,g]=label(n,j)
  let x=a*g
  for(let p=2;p<=x;p++)while(x%p===0){P.add(p);x/=p}
 }
 return [...P].sort((a,b)=>a-b)
}
function val(x,p){if(x===0)return 10000;let k=0;while(x%p===0){x/=p;k++}return k}
function inv(x,m){
 if(m===1)return 0
 let u=1,v=0,b=m
 while(b){let q=Math.floor(x/b);[x,b]=[b,x%b];[u,v]=[v,u-q*v]}
 if(x!==1)throw Error('nonunit')
 return (u%m+m)%m
}
function mul(x,y,m){
 if(x*y<=Number.MAX_SAFE_INTEGER)return x*y%m
 return Number(BigInt(x)*BigInt(y)%BigInt(m))
}

function primeTables(name,p){
 const w=words[name],L=w.length,T=[]
 for(let i=0;i<L;i++)if(w[i]%p===0){
  let good=[],bad=[]
  for(let y=0;y<p;y++){
   let d=y,v=1
   for(let j=i+1;;j++){
    let [a,b,g]=label(name,j)
    if(a%p===0){
     assert.equal(val(a*g,p),1)
     if((d+b*g)%p===0){
      if(v===0)bad.push([y,d*(d+b*g)/p*inv(a*g/p,p)%p])
      else good.push(y)
     }
     break
    }
    v=v*(2*d+b*g)%p
    d=d*(d+b*g)*inv(a*g,p*p)%(p*p)
   }
  }
  T.push({i,good,bad})
 }
 T.forEach(({bad},k)=>{
  const next=T[(k+1)%T.length]
  for(let [,z] of bad)assert(!next.good.includes(z)&&!next.bad.some(([x])=>z===x))
 })
 return T
}

const expected={"W13":[{"i":3,"good":[6,9],"bad":[]},{"i":7,"good":[4,11],"bad":[]}],"A19":[{"i":0,"good":[1,8,13,15],"bad":[]},{"i":4,"good":[3,4,9,10,14,18],"bad":[]}],"B13":[{"i":4,"good":[6,12],"bad":[[9,7]]}],"B19":[{"i":1,"good":[3,6,11,12,13,15,16,17],"bad":[]}],"C37":[{"i":6,"good":[1,3,11,13,19,21,25,26,30,32],"bad":[]}],"D37":[{"i":2,"good":[17,22],"bad":[]},{"i":6,"good":[4,6,13,34],"bad":[]}],"E29":[{"i":5,"good":[],"bad":[[2,17],[5,17],[9,17],[15,17],[21,17],[27,17]]}],"Z13":[{"i":1,"good":[2,11],"bad":[]}],"Z43":[{"i":0,"good":[6,37],"bad":[]}],"F43":[{"i":3,"good":[20,28,29,37],"bad":[]},{"i":7,"good":[24,33],"bad":[]}],"J19":[{"i":1,"good":[5,12],"bad":[]}],"J43":[{"i":5,"good":[5,6,8,9,17,28,29,40],"bad":[[21,4],[36,4]]}]}
const passive=[]
for(let n in words)if(n!=='V'){
 for(let p of n==='E'?[29]:[13,19,37,43]){
  if(primes(n).includes(p)){
   let T=primeTables(n,p)
   assert.deepEqual(T,expected[n+p])
   for(const row of T){
    assert(row.good.length<=({13:2,19:8,29:0,37:10,43:8})[p])
   }
  }else{
   const L=words[n].length,m=p*p
   for(let i=0;i<L;i++){
    let [,b,g]=label(n,i)
    let start=(-b*g*inv(2,m)%m+m)%m,x=start
    for(let j=1;j<=p*L;j++){
     let [a,b,g]=label(n,i+j-1)
     x=mul(mul(x,x+g*b,m),inv(a*g,m),m)
     if(j%L===0&&(x-start)%p===0){
      assert.notEqual(x,start)
      passive.push([n,p,i,j]);break
     }
    }
   }
  }
 }
}
console.log('critical returns',JSON.stringify(passive))
assert.deepEqual(passive,[['W',19,5,8],['W',37,2,24],['W',43,4,8],['D',13,3,8],['Z',19,0,2],['J',13,5,8]])
// Independently exhaust the ten-step binary test from phase 3 of V.
const steps=[]
let M=2**18
for(let j=3;j<13;j++){
 let [a,b,g]=label('V',j),v=2**val(a,2)
 M/=v
 assert(M>=2)
 steps.push([b*g,v,inv(a*g/v,M),M])
}
const counts=steps.map(()=>0)
for(let d=1;d<2**18;d+=2){
 let z=d
 for(let j=0;j<steps.length;j++){
  let [r,v,u,m]=steps[j]
  if((z+r)%(2*v)!==v)break
  z=mul(mul(z,(z+r)/v,m),u,m)
  counts[j]++
 }
}
console.log('V counts',counts)
assert.equal(counts.at(-1),0)


