// solve.js — a fast drop-in for makefun-diff 1.0.0.
//
// Rule (from the competition spec): a text is cut after every '\n' ('\r' is
// part of its line; a last line without '\n' is a line; the empty text has no
// lines). The edit script keeps the common prefix, then the common suffix of
// what is left; between them Myers's greedy search runs d = 0, 1, 2, ... over
// diagonals k = x - y from -d to d in steps of 2, keeping on each diagonal the
// path furthest into the old text, the deletion winning ties, never moving
// past either end, pruning nothing, and following every run of equal lines;
// the first path to reach both ends wins. The patch is the header line, then
// hunks of up to 3 context lines around each change run, runs at most 6 kept
// lines apart sharing a hunk, deletions before insertions, and a line without
// a trailing newline written with one and followed by '%'.
//
// Implementation: lines are interned to small integer ids (one shared Map for
// both texts); Myers runs over a single flat trace array (current V + history,
// off(d) = d*(d+1)/2) with the two edge diagonals unrolled and a sentinel for
// unreachable diagonals; the script is rebuilt by backtracking the trace; the
// patch is emitted into one flat piece array and joined once. Buffers are
// reused across cases (never results).

// Operation codes for edit runs.
const KEEP = 0;
const DEL = 1;
const INS = 2;

// Marker for "no candidate" in the Myers comparison (valid x values are >= 0).
const BAD = -1;
// Sentinel stored in an Int32 trace for an unreachable diagonal. It is the
// largest int32, so SENT + 1 exceeds every line count and the bounds checks
// alone reject it (no explicit sentinel test needed on the deletion side).
const SENT32 = 0x7fffffff;
// Sentinel stored in a Uint16 trace for an unreachable diagonal.
const SENT16 = 65535;

// Initial trace cells: enough for D ~ 2800 without regrowing (off(2800) ~ 3.9M).
const TRACE_INIT_CELLS = 1 << 22;

// ---- Reusable buffers (module level; reused across cases, never results) ----
let internBuf = new Int32Array(65536);
let idBuf16 = new Uint16Array(65536);
let trace16 = new Uint16Array(TRACE_INIT_CELLS);
let trace32 = new Int32Array(TRACE_INIT_CELLS);
// Middle slices for Myers, each with one sentinel cell past its end: the old
// slice ends in 0 (never a real id, ids are 1-based) and the new slice in
// maxId + 1 (above every real id), so the snake loop needs no bounds checks.
let mid16 = new Uint16Array(65536);
let mid32 = new Int32Array(65536);

/** Grow a typed array to at least `need` cells, copying its contents. */
function growTyped(buf, need) {
  let len = buf.length * 2;
  if (len < need) len = need;
  const next = buf instanceof Uint16Array ? new Uint16Array(len) : new Int32Array(len);
  next.set(buf);
  return next;
}

// Myers's greedy search over the interned middle slices A (length N) and B
// (length M), writing the furthest x per (d, diagonal) into the flat trace tr
// (off(d) = d*(d+1)/2, SENT marks unreachable). Returns [runsKind, runsCount,
// trace]: the middle slice's edit script in order, already merged, with the
// common prefix/suffix kept lines folded in.
function myersRuns(A, B, N, M, tr, SENT, prefix, suffix) {
  // d = 0: the initial snake from (0, 0).
  let x = 0;
  let y = 0;
  while (A[x] === B[y]) { ++x; ++y; }
  tr[0] = x;
  let D = 0;
  let K = 0;
  if (x !== N || y !== M) {
    outer:
    for (let d = 1; ; ++d) {
      const p = (d - 1) * d / 2;
      const c = d * (d + 1) / 2;
      const need = c + d + 1;
      if (need > tr.length) tr = growTyped(tr, need);
      // The previous step's cell tr[p+i] is carried forward: diagonal i reads
      // it as its deletion source, diagonal i+1 as its insertion source, so
      // each previous-step cell is loaded once.
      let tPrev = tr[p];
      // i = 0, k = -d: insertion only, from the previous step's i = 0.
      if (tPrev + d <= M) {
        let xx = tPrev;
        let yy = tPrev + d;
        while (A[xx] === B[yy]) { ++xx; ++yy; }
        tr[c] = xx;
        if (xx === N && yy === M) { D = d; K = -d; break outer; }
      } else {
        tr[c] = SENT;
      }
      // Interior i = 1..d-1, k = -d+2i: deletion from i-1 or insertion from i.
      // k and Mk = M + k advance by 2 per diagonal, so neither is recomputed.
      for (let i = 1, k = -d + 2, Mk = M - d + 2; i < d; ++i, k += 2, Mk += 2) {
        const t1 = tPrev;
        const t2 = tr[p + i];
        // t1 + 1 > N rejects a sentinel too (SENT + 1 exceeds N for both widths).
        let x1 = t1 + 1;
        if (x1 > N) x1 = BAD;
        let x2 = t2 === SENT ? BAD : t2;
        if (x2 > Mk) x2 = BAD;
        let xx = x1 >= x2 ? x1 : x2;
        // xx is BAD exactly when both candidates were (BAD is the minimum).
        if (xx === BAD) { tr[c + i] = SENT; tPrev = t2; continue; }
        let yy = xx - k;
        while (A[xx] === B[yy]) { ++xx; ++yy; }
        tr[c + i] = xx;
        if (xx === N && yy === M) { D = d; K = k; break outer; }
        tPrev = t2;
      }
      // i = d, k = d: deletion only, from the previous step's i = d-1.
      if (tPrev + 1 <= N) {
        let xx = tPrev + 1;
        let yy = xx - d;
        while (A[xx] === B[yy]) { ++xx; ++yy; }
        tr[c + d] = xx;
        if (xx === N && yy === M) { D = d; K = d; break outer; }
      } else {
        tr[c + d] = SENT;
      }
    }
  }
  // Backtrack the winning path, collecting (kind, count) segments in reverse.
  const sk = [];
  const sc = [];
  let d = D;
  let k = K;
  while (d > 0) {
    const c = d * (d + 1) / 2;
    const p = (d - 1) * d / 2;
    const i = (k + d) / 2;
    const xx = tr[c + i];
    let isDel;
    let xPrev;
    if (k === -d) { isDel = false; xPrev = tr[p + i]; }
    else if (k === d) { isDel = true; xPrev = tr[p + i - 1]; }
    else {
      const t1 = tr[p + i - 1];
      const t2 = tr[p + i];
      let x1 = t1 === SENT ? BAD : t1 + 1;
      if (x1 > N) x1 = BAD;
      let x2 = t2 === SENT ? BAD : t2;
      if (x2 - k > M) x2 = BAD;
      if (x1 >= x2) { isDel = true; xPrev = t1; }
      else { isDel = false; xPrev = t2; }
    }
    const xMid = isDel ? xPrev + 1 : xPrev;
    const snake = xx - xMid;
    if (snake > 0) { sk.push(KEEP); sc.push(snake); }
    sk.push(isDel ? DEL : INS);
    sc.push(1);
    if (isDel) k -= 1; else k += 1;
    d -= 1;
  }
  const snake0 = tr[0];
  if (snake0 > 0) { sk.push(KEEP); sc.push(snake0); }
  // Forward runs, merged, with the prefix/suffix keeps folded in.
  const rk = [];
  const rc = [];
  if (prefix > 0) { rk.push(KEEP); rc.push(prefix); }
  for (let j = sk.length - 1; j >= 0; --j) {
    const kind = sk[j];
    const cnt = sc[j];
    if (cnt === 0) continue;
    const L = rk.length;
    if (L > 0 && rk[L - 1] === kind) rc[L - 1] += cnt;
    else { rk.push(kind); rc.push(cnt); }
  }
  if (suffix > 0) {
    const L = rk.length;
    if (L > 0 && rk[L - 1] === KEEP) rc[L - 1] += suffix;
    else { rk.push(KEEP); rc.push(suffix); }
  }
  return [rk, rc, tr];
}

// Intern one text's lines into the shared map, appending the line strings to
// `lines` and the 1-based ids to `ids`. Lines are slices of the text
// (indexOf/slice): a slice keeps its '\n' except a last line without one, and
// the empty text has no lines. Slices hash without a copy, which is what makes
// this faster than split + concatenation. Returns [nextId, maxId].
function internText(text, map, nextId, lines, ids) {
  let maxId = 0;
  let start = 0;
  for (;;) {
    const idx = text.indexOf('\n', start);
    const end = idx === -1 ? text.length : idx + 1;
    if (end === start) break;
    const line = text.slice(start, end);
    lines.push(line);
    let id = map.get(line);
    if (id === undefined) { id = nextId++; map.set(line, id); }
    ids.push(id);
    if (id > maxId) maxId = id;
    if (idx === -1) break;
    start = idx + 1;
  }
  return [nextId, maxId];
}

// makefun-diff 1.0.0's answer for one case's input.
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const oldText = input.old;
  const newText = input.new;

  // Tokenize and intern both texts with one shared Map (1-based ids).
  const map = new Map();
  const linesO = [];
  const linesN = [];
  const ids = [];
  let res = internText(oldText, map, 1, linesO, ids);
  let maxId = res[1];
  res = internText(newText, map, res[0], linesN, ids);
  if (res[1] > maxId) maxId = res[1];
  const n = linesO.length;
  const m = linesN.length;

  // Narrow ids/trace: Uint16 when everything fits, else Int32. maxId < 65535
  // (not 65536) so the new slice's sentinel maxId + 1 still fits in Uint16.
  const use16 = maxId < 65535 && n < 65535 && m < 65535;
  let A;
  let B;
  let tr;
  let SENT;
  if (use16) {
    if (n + m > idBuf16.length) idBuf16 = growTyped(idBuf16, n + m);
    idBuf16.set(ids, 0);
    A = idBuf16.subarray(0, n);
    B = idBuf16.subarray(n, n + m);
    tr = trace16;
    SENT = SENT16;
  } else {
    if (n + m > internBuf.length) internBuf = growTyped(internBuf, n + m);
    internBuf.set(ids, 0);
    A = internBuf.subarray(0, n);
    B = internBuf.subarray(n, n + m);
    tr = trace32;
    SENT = SENT32;
  }

  // Common prefix, then common suffix of what is left.
  let prefix = 0;
  while (prefix < n && prefix < m && A[prefix] === B[prefix]) ++prefix;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && A[n - 1 - suffix] === B[m - 1 - suffix]) ++suffix;
  const n2 = n - prefix - suffix;
  const m2 = m - prefix - suffix;

  // Edit runs for the whole texts.
  let rk;
  let rc;
  if (n2 === 0 && m2 === 0) {
    rk = [];
    rc = [];
    if (n > 0) { rk.push(KEEP); rc.push(n); }
  } else if (n2 === 0) {
    rk = [];
    rc = [];
    if (prefix > 0) { rk.push(KEEP); rc.push(prefix); }
    rk.push(INS); rc.push(m2);
    if (suffix > 0) { rk.push(KEEP); rc.push(suffix); }
  } else if (m2 === 0) {
    rk = [];
    rc = [];
    if (prefix > 0) { rk.push(KEEP); rc.push(prefix); }
    rk.push(DEL); rc.push(n2);
    if (suffix > 0) { rk.push(KEEP); rc.push(suffix); }
  } else {
    // Copy the middle slices into the mid buffer with one sentinel cell past
    // each end (old: 0, new: maxId + 1), so Myers's snake needs no bounds
    // checks. Layout: A2 [0, n2+1), B2 [n2+1, n2+1+m2+1).
    let A2;
    let B2;
    if (use16) {
      const need = n2 + 1 + m2 + 1;
      if (need > mid16.length) mid16 = growTyped(mid16, need);
      mid16.set(A.subarray(prefix, n - suffix), 0);
      mid16[n2] = 0;
      mid16.set(B.subarray(prefix, m - suffix), n2 + 1);
      mid16[n2 + 1 + m2] = maxId + 1;
      A2 = mid16.subarray(0, n2 + 1);
      B2 = mid16.subarray(n2 + 1, n2 + 1 + m2 + 1);
    } else {
      const need = n2 + 1 + m2 + 1;
      if (need > mid32.length) mid32 = growTyped(mid32, need);
      mid32.set(A.subarray(prefix, n - suffix), 0);
      mid32[n2] = 0;
      mid32.set(B.subarray(prefix, m - suffix), n2 + 1);
      mid32[n2 + 1 + m2] = maxId + 1;
      A2 = mid32.subarray(0, n2 + 1);
      B2 = mid32.subarray(n2 + 1, n2 + 1 + m2 + 1);
    }
    const res = myersRuns(A2, B2, n2, m2, tr, SENT, prefix, suffix);
    rk = res[0];
    rc = res[1];
    if (use16) trace16 = res[2]; else trace32 = res[2];
  }

  // The change runs: each a stretch of deletions and insertions between two
  // kept lines, at old line o and new line p.
  const chO = [];
  const chP = [];
  const chD = [];
  const chI = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (let j = 0; j < rk.length; ++j) {
    const kind = rk[j];
    const cnt = rc[j];
    if (kind === KEEP) { o += cnt; p += cnt; continue; }
    const L = chO.length;
    if (L > 0 && chO[L - 1] + chD[L - 1] === o && chP[L - 1] + chI[L - 1] === p) {
      if (kind === DEL) { chD[L - 1] += cnt; o += cnt; deleted += cnt; }
      else { chI[L - 1] += cnt; p += cnt; inserted += cnt; }
    } else {
      chO.push(o);
      chP.push(p);
      if (kind === DEL) { chD.push(cnt); chI.push(0); o += cnt; deleted += cnt; }
      else { chD.push(0); chI.push(cnt); p += cnt; inserted += cnt; }
    }
  }

  // The hunks: change runs at most 6 kept lines apart share one.
  let hunks = 0;
  for (let j = 0; j < chO.length; ++j) {
    if (j === 0 || chO[j] - (chO[j - 1] + chD[j - 1]) > 6) ++hunks;
  }

  const lastOld = n - 1;
  const lastNew = m - 1;
  const oldBare = n > 0 && !oldText.endsWith('\n');
  const newBare = m > 0 && !newText.endsWith('\n');
  const out = ['makefun-diff/1 old=' + n + ' new=' + m + ' hunks=' + hunks + ' deleted=' + deleted + ' inserted=' + inserted + '\n'];
  let hs = 0;
  for (let j = 1; j <= chO.length; ++j) {
    if (j < chO.length && chO[j] - (chO[j - 1] + chD[j - 1]) <= 6) continue;
    // Emit hunk hs..j-1.
    const firstO = chO[hs];
    const firstP = chP[hs];
    const lastChO = chO[j - 1];
    const lastChP = chP[j - 1];
    const oldStart = firstO > 3 ? firstO - 3 : 0;
    const newStart = firstP - (firstO - oldStart);
    const rem = n - (lastChO + chD[j - 1]);
    const after = rem > 3 ? 3 : rem;
    const oldEnd = lastChO + chD[j - 1] + after;
    const newEnd = lastChP + chI[j - 1] + after;
    out.push('@ ' + (oldStart + 1) + ' ' + (oldEnd - oldStart) + ' ' + (newStart + 1) + ' ' + (newEnd - newStart) + '\n');
    let at = oldStart;
    for (let c = hs; c < j; ++c) {
      for (; at < chO[c]; ++at) {
        const ln = linesO[at];
        out.push(at === lastOld && oldBare ? '=' + ln + '\n%\n' : '=' + ln);
      }
      for (let q = 0; q < chD[c]; ++q) {
        const idx = chO[c] + q;
        const ln = linesO[idx];
        out.push(idx === lastOld && oldBare ? '-' + ln + '\n%\n' : '-' + ln);
      }
      for (let q = 0; q < chI[c]; ++q) {
        const idx = chP[c] + q;
        const ln = linesN[idx];
        out.push(idx === lastNew && newBare ? '+' + ln + '\n%\n' : '+' + ln);
      }
      at = chO[c] + chD[c];
    }
    for (; at < oldEnd; ++at) {
      const ln = linesO[at];
      out.push(at === lastOld && oldBare ? '=' + ln + '\n%\n' : '=' + ln);
    }
    hs = j;
  }
  return out.join('');
}
