'use strict'
const assert=require('node:assert/strict')
function gcd(a,b){return b?gcd(b,a%b):a}
const word=[8,11,16,13,16,11,8,13]
function check(N,den){
 const E=[]
 for(let a=2;a<=N;a++)for(let b=2;b<=N;b++)for(let g=1;g*b<2*a;g+=2)
  if((a+b)%2 && gcd(a,g*b)===1) E.push([a,b,g])
 const L=E.length
 let pairs=[]
 for(let i=0;i<L;i++)for(let j=0;j<L;j++)if(E[i][1]===E[j][0])pairs.push([i,j])
 let margin=0
 for(const M of [2,30,8,18,22,10,14,16,14]){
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
    for(let d=a;d<a+a*M*b*g;d++){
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
  console.log(N,den?'d':'q',M,rounds,margin,pairs.length)
  if(!pairs.length)break
 }
 const allowed=pairs.map(([i,j])=>[...E[i],...E[j]].join(',')).sort()
 const expected=word.map((a,i)=>[a,word[(i+1)%8],1,word[(i+1)%8],word[(i+2)%8],1].join(',')).sort()
 assert.deepEqual(allowed,N===15?[]:expected)
 return margin
}
for(const N of [15,16])assert.equal(check(N,false),check(N,true))

