'use strict'
const assert=require('node:assert/strict')
// Independent upper bound via adjacent quotient pairs, as in section 11.
const gcd=(a,b)=>b?gcd(b,a%b):a
const E=[]
for(let a=2;a<=15;a++)for(let b=2;b<=15;b++)for(let g=1;g*b<2*a;g+=2)
 if((a+b)%2&&gcd(a,g*b)==1)E.push([a,b,g])
const Ms=[2,128,54,50,98,22,26]
function arc([a,b,g],[,c,h],m){
 let t=new Map()
 for(let q=1;q<m*g*b;q+=2){
  let z=a*q*q+g*h*c
  if(z%(2*g*b))continue
  let s=z/(g*b)-q
  let u=q%m,v=((s%m)+m)%m
  t.set(u,(t.get(u)||0n)|(1n<<BigInt(v)))
 }
 return [...t].map(([u,v])=>[1n<<BigInt(u),v])
}
const G=E.map(e=>E.flatMap((f,j)=>{
 if(e[1]!=f[0])return []
 let T=[]
 for(let m of Ms){let z=arc(e,f,m);if(!z.length)return [];T.push(z)}
 return [[j,T]]
}))
const counts=[],path=[]
let all=[]
function dfs(i,S){
 path.push(i)
 let n=path.length
 counts[n]=(counts[n]||0)+1
 all.push(path.map(k=>E[k]))
 outer:for(let [j,T] of G[i]){
 let R=[]
 for(let m=0;m<T.length;m++){
 let v=0n
 for(let [u,w] of T[m])if(u&S[m])v|=w
 if(!v)continue outer
 R.push(v)
 }
 dfs(j,R)
 }
 path.pop()
}
E.forEach((_,i)=>dfs(i,Ms.map(()=>-1n)))
const bounds=[1,2,3,5,6,8,8,12,12,13,13,16,17,17]
// Exhaust the starting denominator at a single prime to reject extra paths.
// At each step m is a p-power and shrinks by the p-part of a*g.
function residues(P,p){
 let mod=1
 for(let [a,b,g] of P)for(let x=a*g;x%p===0;x/=p)mod*=p
 if(mod===1&&P.at(-1)[1]%p!==0)return [1,[0]]
 mod*=p
 let R=[]
 candidates:for(let x=0;x<mod;x++){
  let d=x,m=mod
  for(let [a,b,g] of P){
   if(p===2&&!(d%2)||a%p===0&&!(d%p))continue candidates
   let u=1,v=a*g
   while(v%p===0){u*=p;v/=p}
   let y=BigInt(d)*BigInt(d+g*b)
   if(y%BigInt(u))continue candidates
   m/=u
   let t=Number(y/BigInt(u)%BigInt(m))
   while(t%v)t+=m
   d=t/v
   if(p===2&&!(d%2)||b%p===0&&!(d%p))continue candidates
  }
  R.push(x)
 }
 return [mod,R]
}

for(let B=3;B<=15;B++){
 let max=0,hits=0
 for(let P of all){
  if(P.length+1<bounds[B-2]||P.some(([a,b])=>a>B||b>B))continue
  if(![2,3,5,7,11,13,17,19,23,29].every(p=>residues(P,p)[1].length))continue
  if(P.length+1>max){max=P.length+1;hits=0}
  if(P.length+1===max)hits++
 }
 assert.equal(max,bounds[B-2])
 console.log(B,max,hits)
}

