'use strict'
// Enumerate all residues in a small 3-adic tree. Test against the most
// favorable possible binary target tree for each input polynomial.
const assert=require('node:assert/strict')
function check(coeff,N){
 const D=coeff.length-1
 assert((D*coeff[D])%3!==0)
 const size=3**N,depth=D*N
 let root={n:0}
 for(let x=0n;x<BigInt(size);x++){
  let v=coeff.reduceRight((r,c)=>r*x+BigInt(c),0n)
  if(v<0n)v+=3n**BigInt(depth)*100n
  let node=root
  for(let i=0;i<depth;i++){
   let digit=Number(v%3n);v/=3n
   node=node[digit]??={n:0}
  }
  node.n++
 }
 function mass(node){
  if(!node)return 0
  if(node.n)return node.n
  const a=mass(node[0]),b=mass(node[1]),c=mass(node[2])
  return a+b+c-Math.min(a,b,c)
 }
 let best=mass(root)
 assert(best<=(1+9*D)*2**N)
 console.log(coeff.join(','),size,best)
}
for(let c of [[0,1],[0,0,1],[1,0,-2,0,1],[0,0,0,0,1],[0,0,0,0,0,1],[0,27,0,0,1]])check(c,8)
