// Run with Node.js, no dependencies. All arithmetic is exact for this grid.
// Enumerate sorted ages from 1 to 19 with repeats. Each packet has unit weight.
(() => {
  function powers(xs, k) {
    return Array.from({length:k}, (_,i) => xs.reduce((s,x)=>s+x**(i+1),0)).join(",");
  }
  function pairs(xs) {
    // Nonnegative differences suffice because the lag counts are symmetric.
    const counts = Array(19).fill(0);
    for (const x of xs) for (const y of xs) if (y >= x) counts[y-x]++;
    return counts.join(",");
  }
  function triples(xs) {
    // Translation-invariant third-order correlation at all ordered positive
    // offsets 0 <= i <= j. Absolute age comes from the first power sum.
    const counts = new Map();
    for (const x of xs) for (const y of xs) if (y >= x)
      for (const z of xs) if (z >= y) {
        const key = (y-x)*19+(z-x);
        counts.set(key,(counts.get(key)||0)+1);
      }
    return [...counts].sort(([a],[b])=>a-b).map(([k,v])=>k+"="+v).join(",");
  }
  function* histories(n,min=1,prefix=[]) {
    if (n===0) { yield prefix; return; }
    for (let x=min; x<=19; x++) yield* histories(n-1,x,[...prefix,x]);
  }
  // Treat the pair/triple functions as the only data supplied to the decoder.
  // Test the full-span identity directly on every input, including repeats.
  function verifyProfile(xs) {
    const c = pairs(xs).split(",").map(Number);
    const L = c.findLastIndex(x=>x!==0);
    const t = new Map(triples(xs).split(",").map(s=>s.split("=").map(Number)));
    const result = [];
    for(let i=0;i<=L;i++) {
      const count = (t.get(i*19+L)||0)/c[L];
      if (!Number.isInteger(count)) throw Error("Non-integral recovery");
      for(let j=0;j<count;j++) result.push(i);
    }
    if(result.join()!==xs.map(x=>x-xs[0]).join()) throw Error("Mismatch");
  }
  function ambiguity(rows, key) {
    const counts = new Map();
    for(const xs of rows) {
      const k=key(xs);
      counts.set(k,(counts.get(k)||0)+1);
    }
    let ambiguous=0;
    for(const count of counts.values()) if (count>1) ambiguous+=count;
    return ambiguous;
  }
  for (const n of [3,4,5]) {
    const rows = [...histories(n)];
    for (const row of rows) verifyProfile(row);
    const p = k=>ambiguity(rows,xs=>powers(xs,k));
    const p4pairs = xs=>powers(xs,4)+"|"+pairs(xs);
    console.log(JSON.stringify({
      n, histories:rows.length, recoveredProfiles:rows.length,
      ambiguousAfterTwo:p(2), ambiguousAfterThree:p(3),
      ambiguousAfterFour:p(4), ambiguousAfterFive:p(5),
      ambiguousAfterFourAndPairs:ambiguity(rows,p4pairs),
      ambiguousAfterFourPairsAndTriples:ambiguity(rows,xs=>p4pairs(xs)+"|"+triples(xs))
    }));
  }
})();
