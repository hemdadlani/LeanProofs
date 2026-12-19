'use strict'
const assert=require('node:assert/strict')
function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
const lcm=(x,y)=>x/gcd(x,y)*y
function trace(a,d){
 const start=a,den=d,ds=[d],qs=[],gs=[]
 let L=d,H=1n,G=1n,C=1n
 for(let n=1;n<=12&&a>1n;n++){
  let q=(d+a-1n)/a
  if(q%2n===0n)q++
  let r=a*q-d,g=gcd(r,d*q),h=gcd(L,q)
  assert(r>0n&&r<2n*a)
  if(h*(r/g)>=2n*a&&!loss)loss={start,den,n,a,d,q,h,g,r}
  let e=d*q/g
  if(e%d&&!drop)drop={start,den,n,a,d,q,g,e}
  let j=gs.length
  let cap=g
  while(j>0){
   j--;cap=lcm(cap,gs[j])
   assert.equal(cap%gcd(q,qs[j]),0n)
  }
  assert.equal(cap%gcd(q,den),0n)
  gs.push(g);qs.push(q);ds.push(e)
  if(n<=4&&qs.some((v,i)=>i<n-1&&gcd(v,q)>1n)&&!repeat)repeat={start,den,qs:qs.slice()}
  H*=h;G*=g;L=lcm(L,q);C=lcm(C,g)
  a=r/g;d=e
  assert.equal(L%d,0n)
  assert.equal(G*d,H*L)
  assert.equal(G%H,0n)
  assert(H*a<start*2n**BigInt(n))
  assert.equal(C%h,0n)
  steps++;if(h===1n)fresh++
 }
}
let steps=0,fresh=0,inputs=0,drop,loss,repeat
for(let d=3n;d<=199n;d+=2n)for(let a=2n;3n*a<2n*d;a++)if(gcd(a,d)===1n){
 inputs++;trace(a,d)
}
console.log({inputs,steps,fresh,drop,loss,repeat})

