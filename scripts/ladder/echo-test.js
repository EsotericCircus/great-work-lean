// Reproduce with node echo-test.js or run in a browser console. No dependencies.
// Numerical illustration only. Source and background carry equal energy per tag.
// The channel is unchanged across the two readings. The receiver selects one
// of the two available streams. The source log is retained for comparison.
(() => {
  const count = 16384, maxLag = 600, delay = 436, errors = 0.1;
  let state = 20261217;
  function uniform() {
    state ^= state << 13;
    state ^= state >>> 17;
    state ^= state << 5;
    return (state >>> 0) / 4294967296;
  }
  const bit = () => uniform() < 0.5 ? -1 : 1;
  const source = Int8Array.from({length: count + maxLag}, bit);
  const echo = Int8Array.from({length: count}, (_,i) =>
    source[maxLag+i-delay] * (uniform() < errors ? -1 : 1));
  const background = Int8Array.from({length: count}, bit);
  function scan(output) {
    // Uncentered signed agreement, not the sample Pearson coefficient.
    return Array.from({length: maxLag + 1}, (_,k) => {
      let s = 0;
      for (let i = 0; i < count; ++i) s += output[i] * source[maxLag+i-k];
      return s / count;
    });
  }
  function strongest(values, skip = -1) {
    let peak = -1, lag = -1;
    values.forEach((value, i) => {
      if (i !== skip && Math.abs(value) > peak) {
        peak = Math.abs(value);
        lag = i;
      }
    });
    return {lag, absoluteScore:peak};
  }
  const signal = scan(echo), control = scan(background);
  const report = {
    count, maxLag, delay, errors,
    echoAtDelay:signal[delay], controlAtDelay:control[delay],
    echoPeak:strongest(signal), otherEchoPeak:strongest(signal,delay),
    controlPeak:strongest(control)
  };
  console.log(JSON.stringify(report,null,2));
  if (report.echoPeak.lag !== delay) throw Error("Failed to recover delay");
})();
