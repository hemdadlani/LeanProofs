// Concatenate this file with frontier.cjs before running, as in report.md.
function audit(X,p,k){
 assert.equal(new Set(X).size,2**k)
 let M=p**BigInt(k)
 const inv26=p===43n?inv(26n,M):inv(2n,M)
 const inv129=p===43n?inv(3n,M):inv(129n,M)
 for(let x of X){
  assert(x>=0n&&x<M)
  let m=M,e=(258n*x+51n)*(2n*x+1n)%m
  for(let i=0;i<k;i++){
   let d=e*(e+43n)
   if(p===13n){
    assert.equal((e+43n)%p,0n)
    d/=p;m/=p
   }
   d=d*inv26%m
   if(p===43n){
    assert.equal((d+78n)%p,0n)
    e=d*(d+78n)/p;m/=p
   }else e=d*(d+78n)
   e=e*inv129%m
  }
 }
}
// x = x13 + P*t; minimize t first, then x13.
// Compare sorted lists of residues divided by P modulo Q.
function crosscheck(k){
 let [X,P]=tree(13n,k),[Y,Q]=tree(43n,k)
 audit(X,13n,k);audit(Y,43n,k)
 let w=inv(P,Q),cmp=(a,b)=>a<b?-1:a>b?1:0
 let left=X.map(x=>x*w%Q).sort(cmp),right=Y.map(y=>y*w%Q).sort(cmp)
 let j=0,best=P*Q
 for(let a of left){
  while(j<right.length&&right[j]<a)j++
  let t=mod(right[j%right.length]-a,Q)
  let candidate=P*t+(a*P%Q)
  if(candidate<best)best=candidate
 }
 console.log('audit',k,258n*best+51n)
 assert.equal(258n*best+51n,102476419357670110681254384850225325962449n)
}
crosscheck(18)
