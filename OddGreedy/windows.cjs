'use strict'

function gcd(a,b){return b?gcd(b,a%b):a}
const word=[8,11,16,13,16,11,8,13]
const assert=require("node:assert/strict")
// A vertex at level k encodes k+1 consecutive edges. E stores its first edge.
function check(N,den){
 let E=[]
 for(let a=2;a<=N;a++)for(let b=2;b<=N;b++)for(let g=1;g*b<2*a;g+=2)
  if((a+b)%2 && gcd(a,g*b)===1) E.push([a,b,g])
 let L=E.length
 let pairs=[]
 for(let i=0;i<L;i++)for(let j=0;j<L;j++)if(E[i][1]===E[j][0])pairs.push([i,j])
 let margin=0
 for(let k=0;k<8;k++){
 for(const M of [2,10,6,14,22,26,18,16,34,38,46,50,54,98,32,42,66,70,58,62,74,78,110,...(k>=3?[242,338,250,162,128,578,722,1058,1250,...(k>=6?[1922,2048,1458]:[])]:[])]){
  let arcs=[]
  for(let [i,j] of pairs){
   let [a,b,g]=E[i],[,c,h]=E[j]
   if(!den){
    for(let q=1;q<M*g*b;q+=2){
     let z=a*q*q+g*h*c
     if(z%(2*g*b))continue
     let s=z/(g*b)-q
     arcs.push([i*M+q%M,j*M+(s%M+M)%M,i*L+j])
    }
   }else{
    // Enumerate positive old denominators, track both denominators directly.
    for(let d=3*a-g*b;d<3*a-g*b+a*M*b*g;d+=2*a){
     if((d+g*b)%(2*a)!==a)continue
     let v=d*((d+g*b)/a)
     if(v%g)continue
     let e=v/g
     if((e+h*c)%(2*b)!==b)continue
     arcs.push([i*M+Math.floor((d%(a*M))/a),j*M+Math.floor((e%(b*M))/b),i*L+j])
    }
   }
  }
  let rounds=0
  while(arcs.length){
   const src=new Set(arcs.map(t=>t[0])),dst=new Set(arcs.map(t=>t[1]))
   const next=arcs.filter(([u,v])=>dst.has(u)&&src.has(v))
   if(next.length===arcs.length)break
   arcs=next;rounds++
  }
  margin+=rounds
  let kept=new Set(arcs.map(t=>t[2]))
  pairs=pairs.filter(([i,j])=>kept.has(i*L+j))

  if(!pairs.length)break
 }
console.log(den?"denominator":"quotient",k,pairs.length,margin)
assert.equal(pairs.length,[803,1016,537,34,30,32,8][k])
if(pairs.length===8)break
// Next level is the directed line graph. Preserve distinct window IDs.
E=pairs.map(([i])=>E[i]);L=E.length
let old=pairs;pairs=[]
for(let i=0;i<L;i++)for(let j=0;j<L;j++)if(old[i][1]===old[j][0])pairs.push([i,j])
}
assert.equal(margin,2610)
const expected=word.map((a,i)=>[a,word[(i+1)%8],1,word[(i+1)%8],word[(i+2)%8],1].join(',')).sort()
assert.deepEqual(pairs.map(([i,j])=>[E[i],E[j]].join(',')).sort(),expected)
}
check(31,false)
check(31,true)
