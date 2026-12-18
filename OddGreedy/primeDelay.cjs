'use strict'
// Finite tests in PrimeDelay.md. The graph here tracks d, whereas the
// Lean checks use -d/a. All step indices count from zero.
const assert = require('node:assert/strict')
const words = {"W":[8,11,16,13,16,11,8,13],"A":[19,20,29,20,19,34,25,34],"B":[16,19,32,29,26,23,34,29],"C":[23,24,25,36,23,30,37,30],"D":[27,32,37,24,35,36,37,40],"F":[18,29,32,43,24,29,36,43],"J":[16,19,32,21,34,43,24,29],"Z":[43,26]}
const gcd = (x,y) => y ? gcd(y,x%y) : x
function inv(x,p) {
  let a=1,b=0,y=p
  while(y){
    const q=Math.floor(x/y)
    ;[x,y]=[y,x%y]
    ;[a,b]=[b,a-q*b]
  }
  assert.equal(x,1)
  return (a%p+p)%p
}
function labels(name) {
  const w=words[name]
  return w.map((a,i)=>{
    const b=w[(i+1)%w.length], g=name==='Z' && a===43 ? 3 : 1
    return {a,r:g*b,g}
  })
}

// Independent check of recent critical images, with a different modulus
// from Lean. The output of the critical point -r/2 is -r²/(4ag).
function checkCritical(L) {
  const p=1000003, m=L.length
  let recent=[]
  for(let i=0;i<17+m;i++){
    const {a,r,g}=L[i%m], next=L[(i+1)%m]
    assert(0<r && r<2*a && 2*a<5*r && a<=43 && r<=78)
    assert(next.a*r<3*a*next.r && next.a*r!==2*a*next.r)
    const u=inv(a*g,p)
    recent=recent.slice(0,16).map(x=>x*(x+r)%p*u%p)
    recent.unshift((p-r*r%p)*inv(4*a*g,p)%p)
    assert.equal(new Set(recent).size,recent.length)
  }
}

// 0 means unexplored, -1 means active or unable to reach zero.
// A positive label is one plus the number of transitions to zero.
function longest(L,p) {
  const size=L.length*p, steps=new Int32Array(size)
  const path=new Int32Array(size)
  const factors=L.map(({a,g})=>inv(a*g,p))
  for(let i=0;i<L.length;i++) steps[i*p]=1
  let best=-1, initial=-1
  for(let v=0;v<size;v++){
    if(steps[v])continue
    let x=v,len=0
    while(!steps[x]){
      steps[x]=-1
      path[len++]=x
      const d=x%p, i=(x-d)/p
      const e=d*(d+L[i].r)%p*factors[i]%p
      x=(i+1)%L.length*p+e
    }
    if(steps[x]<0)continue
    let h=steps[x]
    while(len)steps[path[--len]]=++h
    if(h-2>best){best=h-2;initial=v}
  }
  assert(best>=0)
  // Check an attaining path by odd quotient residues.
  const start=Math.floor(initial/p)
  let d=initial%p
  for(let j=0;j<=best;j++){
    const {a,r,g}=L[(start+j)%L.length]
    const q=(d+r)*inv(a,p)%p
    assert.equal(q===0,j===best)
    d=d*q%p*inv(g,p)%p
  }
  let count=0
  for(const t of steps)if(t>1)count++
  return {j:best,phase:start,d:initial%p,count}
}

// Independent reverse search in the coordinate y=-d/a. Start at zero in
// each phase. Solve x-c*x²=y and keep both distinct nonzero predecessors.
function reverse(L,p) {
  const roots=new Int32Array(p).fill(-1)
  for(let z=0;2*z<p;z++)roots[z*z%p]=z
  const c=L.map(({a,r})=>a*inv(r,p)%p)
  const half=c.map(t=>inv(2*t,p))
  let layer=L.map((_,i)=>i*p),count=0,j=-2
  while(layer.length){
    j++
    const next=[]
    for(const state of layer){
      const y=state%p, i=((state-y)/p+L.length-1)%L.length
      const z=roots[(p+1-4*c[i]*y%p)%p]
      if(z<0)continue
      const x=(1+z)*half[i]%p
      if(x)next.push(i*p+x)
      if(z>0){
        const other=(p+1-z)*half[i]%p
        if(other)next.push(i*p+other)
      }
    }
    count+=next.length
    assert(count<=L.length*(p-1))
    layer=next
  }
  return {j,count}
}

const limit=10000, primes=[]
for(let p=3;p<=limit;p+=2)
  if(!primes.some(q=>q*q<=p && p%q===0))primes.push(p)
for(const name of Object.keys(words)){
  const L=labels(name)
  checkCritical(L)
  let checked=0, ratio={j:-1,p:1}, longestRun={j:-1}, exceptional=[]
  for(let p of primes){
    if(L.some(({a,g})=>gcd(p,a*g)!==1))continue
    const result=longest(L,p)
    assert.deepEqual(reverse(L,p),{j:result.j,count:result.count})
    checked++
    if(result.j*ratio.p>ratio.j*p)ratio={p,...result}
    if(result.j>longestRun.j)longestRun={p,...result}
    assert(8*(result.j-1)<=L.length*(3*p+1))
    if(L.some(({a,r},i)=>{
      const next=L[(i+1)%L.length]
      return (next.a*r-2*a*next.r)%p===0
    }))exceptional.push(p)
  }
  const expected={
    W:[1226,9949,751], A:[1224,5351,712], B:[1223,5471,904], C:[1224,9227,826],
    D:[1224,6869,795], F:[1225,8761,834], J:[1222,9151,952], Z:[1225,8699,367]
  }
  assert.deepEqual([checked,longestRun.p,longestRun.j],expected[name])
  console.log(JSON.stringify({name,checked,ratio,longestRun,exceptional}))
}

// Direct fraction arithmetic for W starting at phase 4.
{
  const W=words.W
  let a=16n,d=44675013n
  const residues=[]
  for(let i=0;i<12;i++){
    let q=(d+a-1n)/a
    if(q%2n===0n)q++
    residues.push(Number(q%7n))
    assert.equal(q%7n===0n,i===11)
    a=a*q-d
    d=d*q
    assert.equal(Number(a),W[(i+5)%8])
    assert.equal(gcd(Number(a),Number(d%a)),1)
  }
  console.log('W starting at 16/44675013, q mod 7:',residues.join(' '))
}
