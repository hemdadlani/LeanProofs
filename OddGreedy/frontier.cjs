'use strict'
const assert = require('node:assert/strict')
const mod=(x,m)=>(x%m+m)%m
function inv(a,m){
 let x=1n,y=0n,b=m
 while(b){let t=a/b;[a,b]=[b,a%b];[x,y]=[y,x-t*y]}
 assert.equal(a,1n);return mod(x,m)
}
// q0=6x+3. Compute the free digit of q_i and its slope in x.
function tree(p,k){
 const roots=[]
 for(let r=0n;r<p;r++)if((r*r+3n)%p===0n)roots.push(r)
 assert.equal(roots.length,2)
 let powers=[1n],coef=[]
 for(let j=1;j<=k;j++){
  powers.push(powers[j-1]*p)
  coef[j]=[[43n,78n],[26n,43n]].map(([a,b])=>a*inv(b%p?b:b/p,powers[j])%powers[j])
 }
 const inverses=Array.from({length:Number(p)},(_,j)=>j?inv(BigInt(j),p):0n)
 let X=[0n]
 for(let n=0;n<k;n++){
  let next=[]
  for(let x of X){
   let q=6n*x+3n,s=6n,j=n+1
   for(let i=0;i<2*n+(p===43n?1:0);i++){
    let h=i%2,c=coef[j][h],loss=(h?43n:78n)%p===0n
    let z=q*q+3n
    if(loss){assert.equal(z%p,0n);z/=p;j--}
    s=mod(s*(2n*c*q-(loss?p:1n)),p)
    q=mod(c*z-q,powers[j])
   }
   assert.equal(j,1);assert(s!==0n)
   for(let r of roots)next.push(x+powers[n]*mod((r-q)*inverses[Number(s)],p))
  }
  X=next
 }
 return [X,powers[k]]
}
function minimum(k){
 let [X,P]=tree(13n,k),[Y,Q]=tree(43n,k)
 let u=inv(Q,P)*Q,v=inv(P,Q)*P,N=P*Q
 let ys=Y.map(y=>y*v%N).sort((a,b)=>a<b?-1:a>b?1:0)
 let best=N
 for(let x of X){
  let a=x*u%N
  if(a+ys[0]<best)best=a+ys[0]
  let l=0,r=ys.length
  while(l<r){let m=(l+r)>>1;if(ys[m]+a<N)l=m+1;else r=m}
  if(l<ys.length&&a+ys[l]-N<best)best=a+ys[l]-N
 }
 return 258n*best+51n
}
// Check genuine fraction transitions from d, retaining precision for gcd.
function trace(d,L){
 let m=6708n**BigInt(L+2),a=43n
 for(let j=1n;j<87n;j++)m*=j
 for(let i=0;i<L;i++){
  d%=m
  let r=mod(a-d,2n*a),q=(d+r)/a
  if(!r)return [i,0n]
  assert.equal(m%(a*r),0n)
  let h=r,t=d*q
  while(t)[h,t]=[t,h%t]
  a=r/h
  if(a!==(i%2?43n:26n))return [i,a]
  d=d*q/h;m/=6708n
 }
 return [L,a]
}
for(let k of [1,2,3,6,10,14,18]){
 let d=minimum(k)
 console.log(k,String(d),trace(d,2*k))
 if(k===3)assert.equal(d,1883554593n)
}

const witness=102476419357670110681254384850225325962449n
assert.deepEqual(trace(witness,39),[38,8n])
console.log("38 alternating transitions, then 8")
