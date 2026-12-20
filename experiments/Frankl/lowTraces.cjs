'use strict'
// LowTraces.md. Bit masks on eight points, exact integer arithmetic.
const assert = require('node:assert/strict')
const masks = Array.from({length:256}, (_,x)=>x)
const size = masks.map(x=>x.toString(2).split('1').length-1)
const tests = [[3,3,0], [4,7,0], [5,5,0], [4,3,11], [5,2,11]]
const visits = tests.map(()=>0)
let graphs=0, bases=0

// Try to force 'limit' members of D of one rank. The trace family is
// closed under adjoining each of these members, even if it omits zero.
function check(base) {
  bases++
  tests.forEach(([rank,limit,extra],index)=>{
    const pool=masks.filter(x=>size[x]===rank)
    const cost=x=>28*(size[x]-3)+extra
    function visit(G,start,room,left,cover) {
      visits[index]++
      if(room<=0) return
      if(!left) {
        if(rank===3 && size[cover]<=5) return // FC(3,5)
        throw new Error(JSON.stringify({rank,limit,base,G,cover}))
      }
      const has=new Set(G)
      for(let i=start;i<=pool.length-left;i++) {
        const d=pool[i], add=new Set()
        let remaining=room
        for(const g of G) {
          const a=g|d
          if(has.has(a)||add.has(a)) continue
          add.add(a)
          remaining-=cost(a)
          if(remaining<=0) break
        }
        if(remaining>0) visit(G.concat([...add]),i+1,remaining,left-1,cover|d)
      }
    }
    visit(base,0,-base.reduce((v,x)=>v+cost(x),0),limit,0)
  })
}

function generate(s) {
  const pairs=[]
  for(let j=s;j<8;j++) for(let i=0;i<j;i++) pairs.push([i,j])
  const G=[255]
  for(let a=1;a<Math.min(255,1<<s);a++) G.push(a)
  const has=new Uint8Array(256), degree=Array(8).fill(0)
  for(const x of G) has[x]=1
  function visit(start,cost) {
    graphs++
    if(cost>=3+pairs.length-start) return
    if(cost<3 && degree.every((d,i)=>!i||i===s||d<=degree[i-1])) {
      if(cost<0) check(G)
      check(G.concat(0))
    }
    const n=G.length
    for(let h=start;h<pairs.length;h++) {
      const [i,j]=pairs[h], a=(1<<i)|(1<<j)
      let next=cost-1
      G.push(a)
      has[a]=1
      for(let b=0;b<n;b++) {
        const x=G[b]|a
        if(has[x]) continue
        G.push(x)
        has[x]=1
        next+=size[x]-3
      }
      degree[i]++
      degree[j]++
      visit(h+1,next)
      degree[i]--
      degree[j]--
      while(G.length>n) has[G.pop()]=0
    }
  }
  visit(0,G.reduce((c,x)=>c+size[x]-3,0))
}
for(let s=0;s<=8;s++) generate(s)
console.log({graphs,bases,visits})
assert.equal(graphs,691678)
assert.equal(bases,245)
assert.deepEqual(visits,[36210,9822,1983,300,263])
