// Deny vs. monitor model: JavaScript port of deny_monitor_model.py (same names, camelCase).
// Illustrative parameters only. The project layer uses a notional example, not a threat model.
(function (root) {
  function erf(x) {
    // Abramowitz and Stegun 7.1.26, max error about 1.5e-7
    const s = x < 0 ? -1 : 1; x = Math.abs(x);
    const t = 1 / (1 + 0.3275911 * x);
    const y = 1 - (((((1.061405429 * t - 1.453152027) * t) + 1.421413741) * t - 0.284496736) * t + 0.254829592) * t * Math.exp(-(x * x));
    return s * y;
  }
  function lognormCdf(x, median, sdLog) {
    if (x <= 0) return 0;
    const z = (Math.log(x) - Math.log(median)) / sdLog;
    return 0.5 * (1 + erf(z / Math.SQRT2));
  }

  // Natural units: loss in misuse incidents (one success = 1), reported per 100 malicious groups;
  // false positives in legitimate customers; adversary risk taste as a deterrence threshold.
  const DEFAULTS = {
    deterrenceThreshold: 0.25, thresholdSpread: 0.8,
    substituteChance: 0.9, substituteCost: 0.1, coverage: 0.1, memberScreening: 0.6,
    detection: 0.5, enforcement: 0.5, referralSuccess: 0.4,
    publicityRedirect: 0.5, publicityCost: 0.3, leak: 0.1,
    displacedHarm: 0.8, arrestValue: 0.2,
    maliciousShare: 0.05, denialsPerIncident: 84, monitorBurden: 0.2, referBurden: 0.3,
    groupsPerRound: 10, nRounds: 20, priorWeight: 10,
    priorBelievedRisk: 0.10, priorBelievedSubRisk: 0.05, priorBelievedRefusal: 0.20,
  };
  const PER = 100;

  // Grounding denialsPerIncident: cost of one misuse / cost of one wrongful refusal (2026 dollars).
  // Sources and reasoning are in deny_monitor_model.py.
  const MISUSE_COST = { fraud: 7900, assault: 167000, death: 14000000 };
  const REFUSAL_COST = { low: 300, mid: 2000, high: 12500 };

  const penaltyRatioFromThreshold = th => (1 - th) / th;
  const thresholdFromPenaltyRatio = r => 1 / (1 + r);
  function thresholdRange(P, z) {
    z = z || 1.2816;
    const m = penaltyRatioFromThreshold(P.deterrenceThreshold);
    return [thresholdFromPenaltyRatio(m * Math.exp(z * P.thresholdSpread)),
            thresholdFromPenaltyRatio(m * Math.exp(-z * P.thresholdSpread))];
  }

  const SCENARIOS = {
    'dna-single': { name: 'DNA synthesis, single firm', substituteChance: 0.9, substituteCost: 0.1, coverage: 0.1, detection: 0.5 },
    'dna-industry': { name: 'DNA synthesis, industry-wide', substituteChance: 0.5, substituteCost: 0.1, coverage: 0.8, detection: 0.5 },
    'cro-single': { name: 'Cell lines via CRO, single firm', substituteChance: 0.6, substituteCost: 0.3, coverage: 0.1, detection: 0.7 },
    'cro-industry': { name: 'Cell lines via CRO, industry-wide', substituteChance: 0.25, substituteCost: 0.3, coverage: 0.8, detection: 0.7 },
  };

  function run(policy, publicity, P) {
    const penaltyMedian = penaltyRatioFromThreshold(P.deterrenceThreshold);
    const dEff = P.detection * (1 - P.publicityCost * publicity);
    const vis = P.leak + (1 - P.leak) * publicity;
    const legitPerGroup = (1 - P.maliciousShare) / P.maliciousShare;
    const customers = {
      denied: policy !== 'M' ? legitPerGroup : 0,
      monitored: policy === 'M' ? legitPerGroup : 0,
      referred: policy === 'DR' ? legitPerGroup : 0,
    };
    const denialEquivalents = customers.denied + P.monitorBurden * customers.monitored + P.referBurden * customers.referred;
    const fpIncidents = denialEquivalents / P.denialsPerIncident;
    const proceedShare = k => lognormCdf((1 - k) / k, penaltyMedian, P.thresholdSpread);
    let aCaught = P.priorWeight * P.priorBelievedRisk, aOk = P.priorWeight * (1 - P.priorBelievedRisk);
    let sCaught = P.priorWeight * P.priorBelievedSubRisk, sBlock = P.priorWeight * P.priorBelievedRefusal;
    let sOk = P.priorWeight * (1 - P.priorBelievedSubRisk - P.priorBelievedRefusal);
    const d0 = P.detection;
    let cCaught = aCaught, cOk = aOk;
    const redirectShare = P.publicityRedirect * P.substituteChance * (1 - P.coverage);
    const rounds = [];
    for (let t = 0; t < P.nRounds; t++) {
      const out = { deterred: 0, interdicted: 0, succeeded: 0, displaced: 0, blocked: 0 };
      let belief;
      if (policy === 'M') {
        belief = aCaught / (aCaught + aOk);
        const proceed = proceedShare(belief);
        const proceed0 = proceedShare(cCaught / (cCaught + cOk));
        const redirected = Math.max(0, proceed0 - proceed) * redirectShare;
        out.deterred = 1 - proceed - redirected;
        out.displaced = redirected;
        cCaught += P.groupsPerRound * P.leak * proceed0 * d0 * P.enforcement;
        cOk += P.groupsPerRound * proceed0 * (1 - d0 * P.enforcement);
        out.interdicted = proceed * dEff * P.enforcement;
        out.succeeded = proceed * (1 - dEff * P.enforcement);
        aCaught += P.groupsPerRound * vis * out.interdicted;
        aOk += P.groupsPerRound * out.succeeded;
      } else {
        const tot = sCaught + sBlock + sOk;
        belief = sCaught / tot;
        const refusal = sBlock / tot;
        const sub = P.substituteChance * lognormCdf((1 - belief - refusal - P.substituteCost) / belief, penaltyMedian, P.thresholdSpread);
        out.deterred = 1 - sub;
        let caught, blocked;
        if (policy === 'DR') { caught = sub * P.coverage * P.referralSuccess; blocked = sub * P.coverage * (1 - P.referralSuccess); }
        else { caught = 0; blocked = sub * P.coverage * P.memberScreening; }
        out.interdicted = caught; out.blocked = blocked; out.displaced = sub - caught - blocked;
        sCaught += P.groupsPerRound * vis * caught;
        sBlock += P.groupsPerRound * blocked;
        sOk += P.groupsPerRound * out.displaced;
      }
      const incidents = out.succeeded + P.displacedHarm * out.displaced;
      const harmNet = incidents - P.arrestValue * out.interdicted;
      rounds.push(Object.assign({ t: t + 1, belief, incidents, harmNet, fpIncidents, loss: harmNet + fpIncidents }, out));
    }
    const avg = {};
    for (const key of ['deterred', 'interdicted', 'succeeded', 'displaced', 'blocked', 'incidents', 'harmNet', 'fpIncidents', 'loss']) {
      avg[key] = rounds.reduce((s, r) => s + r[key], 0) / P.nRounds;
    }
    for (const key of ['incidents', 'harmNet', 'fpIncidents', 'loss']) avg[key] *= PER;
    const prevented = PER - avg.incidents;   // against every flagged malicious group succeeding
    avg.prevented = prevented;
    for (const kind of ['denied', 'monitored', 'referred']) {
      const n = customers[kind];
      avg['customers' + kind[0].toUpperCase() + kind.slice(1)] = n * PER;
      avg[kind + 'PerPrevented'] = !n ? 0 : prevented > 1e-9 ? n * PER / prevented : Infinity;
    }
    return { rounds, avg };
  }

  // Best policy as denialsPerIncident rises from 1 to 10,000: [{ from, policy, publicity }, ...].
  // Misuse does not depend on the exchange rate, so each policy needs only one run.
  const POLICIES = [['M', 0], ['M', 1], ['D', 0], ['DR', 0], ['DR', 1]];
  function tippingPoints(P, steps) {
    steps = steps || 2000;
    const runs = POLICIES.map(([policy, publicity]) => ({ policy, publicity, a: run(policy, publicity, P).avg }));
    const out = [];
    for (let i = 0; i <= steps; i++) {
      const x = Math.pow(10, 4 * i / steps);
      const loss = r => r.a.harmNet + r.a.fpIncidents * P.denialsPerIncident / x;
      const b = runs.reduce((p, q) => (loss(q) < loss(p) ? q : p));
      const last = out[out.length - 1];
      if (!last || last.policy !== b.policy || last.publicity !== b.publicity) out.push({ from: x, policy: b.policy, publicity: b.publicity });
    }
    return out;
  }

  // ---- project layer (notional example) ----
  const PROJECT_DEFAULTS = {
    flagChance: 0.3, weakSignal: 0.5, enforcement: 0.5, referralSuccess: 0.4, memberScreening: 0.6,
    aggregatorSuccess: 0.5, flagThreshold: 2, weakSignalLegit: 0.05, flagChanceLegit: 0.02,
    publicity: 0, compartmentalisation: 0.6, sectorCoverage: 0.8, firmCoverage: 0.1,
  };
  const COMPONENTS = [
    { name: 'DNA synthesis', sFirm: 0.9, sSector: 0.5, d: 0.5 },
    { name: 'Cell lines via CRO', sFirm: 0.6, sSector: 0.25, d: 0.7 },
    { name: 'Lab equipment', sFirm: 0.9, sSector: 0.7, d: 0.3 },
  ];
  const LEVELS = [
    { key: 'firm', name: 'Single firm', sector: false, agg: false },
    { key: 'sector', name: 'Sector clearinghouses', sector: true, agg: false },
    { key: 'cross', name: 'Cross-sector aggregator', sector: true, agg: true },
  ];

  function projectRun(policy, level, PP, comps) {
    comps = comps || COMPONENTS;
    const r = level.sector ? PP.sectorCoverage : PP.firmCoverage;
    let running = new Map([[0, 1]]);
    let caught = 0, blocked = 0;
    const cap = PP.flagThreshold;
    for (const c of comps) {
      const s = level.sector ? c.sSector : c.sFirm;
      const link = level.agg ? 1 - PP.compartmentalisation * PP.publicity : 1;
      const seen = r * link * (1 - (1 - PP.weakSignal) * (1 - PP.flagChance));
      let pC, pB;
      if (policy === 'M') { pC = PP.flagChance * c.d * PP.enforcement; pB = 0; }
      else {
        const mc = policy === 'DR' ? PP.referralSuccess : 0;
        const mb = policy === 'DR' ? 1 - PP.referralSuccess : PP.memberScreening;
        pC = PP.flagChance * s * r * mc;
        pB = PP.flagChance * ((1 - s) + s * r * mb);
      }
      const pA = 1 - pC - pB;
      const nxt = new Map();
      for (const [n, pr] of running) {
        caught += pr * pC; blocked += pr * pB;
        for (const [inc, pi] of [[1, seen], [0, 1 - seen]]) {
          const k = Math.min(n + inc, cap);
          nxt.set(k, (nxt.get(k) || 0) + pr * pA * pi);
        }
      }
      running = nxt;
    }
    const aggCaught = level.agg ? PP.aggregatorSuccess * (running.get(cap) || 0) : 0;
    let total = 0; for (const v of running.values()) total += v;
    return { complete: total - aggCaught, caught: caught + aggCaught, blocked, aggCaught };
  }

  root.DM = { lognormCdf, DEFAULTS, PER, MISUSE_COST, REFUSAL_COST, SCENARIOS, run, tippingPoints, thresholdRange, penaltyRatioFromThreshold, PROJECT_DEFAULTS, COMPONENTS, LEVELS, projectRun };
})(typeof window !== 'undefined' ? window : globalThis);
