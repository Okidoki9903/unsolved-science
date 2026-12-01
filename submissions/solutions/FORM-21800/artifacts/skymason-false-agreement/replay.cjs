// Run with Node.js 18+ as: node replay.cjs
// Four workers use synchronous pair averaging. A receive-side fault adds one
// to a single outgoing message before the receiver takes the pair mean.
function experiment() {
  const start = [0, 0, 0, 4];
  const pairs = [[0, 1], [1, 2], [2, 3], [3, 0]];
  const limit = 24;
  const positions = 12;
  function run(faultStep, recipient, save) {
    let state = start.slice();
    let first = null;
    const trace = [];
    for (let step = 1; step <= limit; step++) {
      const [a, b] = pairs[(step - 1) % pairs.length];
      const average = (state[a] + state[b]) / 2;
      const before = state.slice();
      state[a] = average + (step === faultStep && recipient === 0 ? 0.5 : 0);
      state[b] = average + (step === faultStep && recipient === 1 ? 0.5 : 0);
      const total = state.reduce((s, x) => s + x, 0);
      if (total !== (faultStep > 0 && faultStep <= step ? 4.5 : 4)) throw Error('Conservation check failed');
      // All inputs are dyadic. Within 24 exchanges exact binary64
      // arithmetic covers every state, including the integer comparisons.
      const agreement = 100 * (Math.max(...state) - Math.min(...state)) <= 1;
      const wrong = state.every(x => 20 * Math.abs(x - 1) > 1);
      if (save) trace.push({step, pair: [a,b], before, after: state.slice(), agreement, wrong});
      if (agreement && wrong && first === null) first = step;
    }
    return {first, trace};
  }
  if (run(0, 0, false).first !== null) throw Error('Control reported false agreement');
  const cases = [];
  for (let faultStep = 1; faultStep <= positions; faultStep++) {
    for (let recipient = 0; recipient < 2; recipient++) {
      cases.push({faultStep, receivingWorker: pairs[(faultStep-1)%4][recipient], recipient, first: run(faultStep, recipient, false).first});
    }
  }
  const hits = cases.filter(x => x.first !== null).sort((a,b) => a.first-b.first || a.faultStep-b.faultStep || a.recipient-b.recipient);
  const w = hits[0];
  return {protocol: {initial: start, pairs, limit, faultPositions: positions, agreement: 'max - min <= 0.01', error: 'every |x-1| > 0.05'},
    cases, falseAgreementCases: hits.length, shortest: w, witness: w ? run(w.faultStep,w.recipient,true).trace.slice(0,w.first) : []};
}
if (typeof module !== 'undefined' && require.main === module) console.log(JSON.stringify(experiment(), null, 2));
