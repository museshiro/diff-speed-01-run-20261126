// Fast drop-in for makefun-diff 1.0.0: run(input) returns exactly make.fun's own patch of
// { old, new }, as one JSON string, following the rule in the kit's RULES.txt and in the
// reference header (vendor/makefun-diff/index.js): lines are cut after every "\n"; two lines
// are equal only when the same code units, newline or its absence included; the common prefix
// is kept, then the common suffix of what is left; between them Myers's greedy search keeps,
// on each diagonal, the path reaching furthest into the old text, and when a deletion and an
// insertion reach the same point the deletion's (jsdiff takes the insertion's); no move past
// either text's end, no edge diagonal pruned, every run of equal lines followed as far as it
// goes; the first path to reach both ends is the script. The patch header is
// "makefun-diff/1 old=N new=M hunks=H deleted=D inserted=I", each hunk "@ os ol ns nl" with
// up to 3 kept lines before and after each change run, runs at most 6 kept lines apart sharing
// a hunk, deletions before insertions in a run; a line with no final newline is written with
// one and followed by a line "%". Identical texts are the header alone.
//
// Speed: lines are interned once to small integer ids (a Map from line string to id, shared
// by both texts), so every comparison in the search is an integer comparison; the Myers
// search keeps its whole V trace as one small Int32Array per round (diagonal k at index
// k + d, -2 meaning "no path"), so no object is allocated per search step; the winning
// path is rebuilt by walking that trace backwards and re-applying the forward tie-break at
// each step, which reproduces the reference's edit script exactly; the patch is emitted as
// pieces into one array and joined once, so no per-line string is built by concatenation.

const KEEP = 0;
const DEL = 1;
const INS = 2;

/** The kept lines a hunk shows before and after each change run. */
const CONTEXT = 3;

/** The id of a line, interning it on first sight (the map is shared by both texts). */
function intern(map, line) {
  let id = map.get(line);
  if (id === undefined) {
    id = map.size;
    map.set(line, id);
  }
  return id;
}

/**
 * A text's lines, each with its "\n" (the last one without, when the text does not end in
 * one), and the same lines as integer ids. The empty text has no lines; "\n" has one.
 */
function tokenize(text, map) {
  const lines = [];
  const ids = [];
  let start = 0;
  const len = text.length;
  while (start < len) {
    const nl = text.indexOf('\n', start);
    if (nl === -1) {
      const line = text.slice(start);
      lines.push(line);
      ids.push(intern(map, line));
      break;
    }
    const line = text.slice(start, nl + 1);
    lines.push(line);
    ids.push(intern(map, line));
    start = nl + 1;
  }
  return { lines, ids: Int32Array.from(ids) };
}

/**
 * The runs of the edit script of a into b: [{ kind, count }], in order, kinds KEEP/DEL/INS.
 * The forward search is the reference's Myers (same diagonals, same order, same tie-break,
 * same bounds); the runs are rebuilt by walking the stored V trace backwards.
 */
function myersRuns(a, b) {
  const n = a.length;
  const m = b.length;
  // The trace: trace[d] is an Int32Array of length 2d+1, diagonal k at index k + d; -2 is no path.
  const trace = [];
  // d = 0: the snake from (-1, -1) along diagonal 0.
  let x = -1;
  const lim0 = n < m ? n : m;
  while (x + 1 < lim0 && a[x + 1] === b[x + 1]) x++;
  const v0 = new Int32Array(1);
  v0[0] = x;
  trace.push(v0);
  if (x + 1 >= n && x + 1 >= m) return backtrack(trace, n, m, 0, 0);
  for (let d = 1; d <= n + m; d++) {
    const prev = trace[d - 1];
    const prevLen = prev.length;
    const v = new Int32Array(2 * d + 1);
    let winK = 0;
    let found = false;
    // Sliding window over prev: iteration k reads prev[k+d-2] (rmX) and prev[k+d] (adX);
    // the next iteration reuses adX as its rmX, so prev is read once per step. At k = -d
    // there is no remove path, at k = d no add path.
    let rmX = -2;
    let adX = prev[0];
    let ad = 0;
    for (let k = -d, ki = 0; k <= d; k += 2, ki += 2) {
      const canRemove = rmX !== -2 && rmX + 1 < n;
      const canAdd = adX !== -2 && adX - k < m;
      if (!canRemove && !canAdd) {
        v[ki] = -2;
      } else {
        // The deletion's point when both reach one point (byDeletion >= byInsertion).
        const byDel = canRemove ? rmX + 1 : -2;
        const byIns = canAdd ? adX : -2;
        let xx = byDel >= byIns ? rmX + 1 : adX;
        // The snake: y = xx - k, so yy + 1 < m is xx + 1 < m + k.
        const lim = n < m + k ? n : m + k;
        while (xx + 1 < lim && a[xx + 1] === b[xx + 1 - k]) xx++;
        v[ki] = xx;
        if (xx + 1 >= n && xx - k + 1 >= m) {
          winK = k;
          found = true;
          break;
        }
      }
      // Slide: this step's add path is the next step's remove path.
      rmX = adX;
      ad += 2;
      adX = ad < prevLen ? prev[ad] : -2;
    }
    trace.push(v);
    if (found) return backtrack(trace, n, m, d, winK);
  }
  throw new Error('makefun-diff: the search ended without reaching both ends');
}

/** Rebuild the runs from the trace, walking the winning path (d, k) backwards to (0, 0). */
function backtrack(trace, n, m, d, k) {
  // [count, kind] pairs in reverse order (nearest the end first).
  const rev = [];
  let x = trace[d][k + d];
  for (let dd = d; dd >= 1; dd--) {
    const prev = trace[dd - 1];
    const prevLen = prev.length;
    const rmIdx = k - 1 + (dd - 1);
    const adIdx = k + 1 + (dd - 1);
    const rmX = rmIdx >= 0 && rmIdx < prevLen ? prev[rmIdx] : -2;
    const adX = adIdx >= 0 && adIdx < prevLen ? prev[adIdx] : -2;
    const canRemove = rmX !== -2 && rmX + 1 < n;
    const canAdd = adX !== -2 && adX - k < m;
    const byDel = canRemove ? rmX + 1 : -2;
    const byIns = canAdd ? adX : -2;
    let x0;
    let del;
    if (byDel >= byIns) {
      x0 = rmX + 1;
      del = true;
    } else {
      x0 = adX;
      del = false;
    }
    const keep = x - x0;
    if (keep > 0) rev.push(keep, KEEP);
    rev.push(1, del ? DEL : INS);
    if (del) {
      k = k - 1;
      x = rmX;
    } else {
      k = k + 1;
      x = adX;
    }
  }
  const keep0 = x + 1;
  if (keep0 > 0) rev.push(keep0, KEEP);
  const runs = [];
  for (let i = rev.length - 2; i >= 0; i -= 2) {
    const count = rev[i];
    const kind = rev[i + 1];
    const last = runs[runs.length - 1];
    if (last !== undefined && last.kind === kind) last.count += count;
    else runs.push({ kind, count });
  }
  return runs;
}

/** make.fun's own patch of input.old into input.new, as one string. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const map = new Map();
  const A = tokenize(input.old, map);
  const B = tokenize(input.new, map);
  const a = A.ids;
  const b = B.ids;
  const n = a.length;
  const m = b.length;
  // The common prefix, then the common suffix of what is left.
  let prefix = 0;
  const preLim = n < m ? n : m;
  while (prefix < preLim && a[prefix] === b[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && a[n - 1 - suffix] === b[m - 1 - suffix]) suffix++;
  const runs = [];
  if (prefix > 0) runs.push({ kind: KEEP, count: prefix });
  runs.push(...myersRuns(a.subarray(prefix, n - suffix), b.subarray(prefix, m - suffix)));
  if (suffix > 0) runs.push({ kind: KEEP, count: suffix });

  // The change runs: each a stretch of deletions and insertions between two kept lines.
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (const r of runs) {
    if (r.kind === KEEP) {
      o += r.count;
      p += r.count;
      continue;
    }
    let c = changes[changes.length - 1];
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (r.kind === DEL) {
      c.dels += r.count;
      o += r.count;
      deleted += r.count;
    } else {
      c.ins += r.count;
      p += r.count;
      inserted += r.count;
    }
  }

  // The hunks: change runs at most 2 * CONTEXT kept lines apart share one.
  const hunks = [];
  for (const c of changes) {
    const h = hunks[hunks.length - 1];
    const prev = h !== undefined ? h[h.length - 1] : undefined;
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }

  const aLines = A.lines;
  const bLines = B.lines;
  const oldBare = !input.old.endsWith('\n');
  const newBare = !input.new.endsWith('\n');
  const out = [`makefun-diff/1 old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  // A line as the patch writes it: its op, the line, and "%" on a line of its own when it
  // had no newline (only the last line of a text can lack one). Pieces, joined once below.
  const pushLine = (op, line, bare) => {
    out.push(op, line);
    if (bare) out.push('\n%\n');
  };
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - CONTEXT);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(CONTEXT, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) pushLine('=', aLines[at], oldBare && at === n - 1);
      for (let i = 0; i < c.dels; i++) pushLine('-', aLines[c.o + i], oldBare && c.o + i === n - 1);
      for (let i = 0; i < c.ins; i++) pushLine('+', bLines[c.p + i], newBare && c.p + i === m - 1);
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) pushLine('=', aLines[at], oldBare && at === n - 1);
  }
  return out.join('');
}
