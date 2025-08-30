// solver.js
// Usage: node solver.js test1.json

'use strict';
const fs = require('fs');

/** Rational with BigInt (same helper code as before) */
function gcdBigInt(a, b) {
  a = a < 0n ? -a : a;
  b = b < 0n ? -b : b;
  while (b !== 0n) {
    const t = a % b;
    a = b;
    b = t;
  }
  return a;
}
class Rational {
  constructor(num, den = 1n) {
    if (den === 0n) throw new Error('Zero denominator');
    if (typeof num !== 'bigint') num = BigInt(num);
    if (typeof den !== 'bigint') den = BigInt(den);
    if (den < 0n) { num = -num; den = -den; }
    const g = gcdBigInt(num < 0n ? -num : num, den);
    this.n = num / g;
    this.d = den / g;
  }
  static zero() { return new Rational(0n, 1n); }
  static fromBigInt(bi) { return new Rational(bi, 1n); }
  isZero() { return this.n === 0n; }
  add(r) { return new Rational(this.n * r.d + r.n * this.d, this.d * r.d); }
  sub(r) { return new Rational(this.n * r.d - r.n * this.d, this.d * r.d); }
  mul(r) { return new Rational(this.n * r.n, this.d * r.d); }
  div(r) { if (r.n === 0n) throw new Error('Division by zero rational'); return new Rational(this.n * r.d, this.d * r.n); }
  toString() { if (this.d === 1n) return this.n.toString(); return `${this.n.toString()}/${this.d.toString()}`; }
  toExactIntegerIfPossible() { if (this.d === 1n) return this.n; return null; }
}

/** helpers for parsing and powering */
function charToDigit(c) {
  if (c >= '0' && c <= '9') return c.charCodeAt(0) - 48;
  const lc = c.toLowerCase();
  if (lc >= 'a' && lc <= 'z') return lc.charCodeAt(0) - 97 + 10;
  throw new Error(`Invalid digit char '${c}'`);
}
function parseBigIntInBase(str, base) {
  base = Number(base);
  if (!(base >= 2 && base <= 36)) throw new Error('Unsupported base: ' + base);
  let res = 0n;
  for (let ch of str.trim()) {
    if (ch === '_') continue;
    const digit = charToDigit(ch);
    if (digit >= base) throw new Error(`Digit '${ch}' >= base ${base}`);
    res = res * BigInt(base) + BigInt(digit);
  }
  return res;
}
function powBigInt(base, exp) {
  let b = typeof base === 'bigint' ? base : BigInt(base);
  let e = Number(exp);
  let r = 1n;
  while (e > 0) {
    if (e & 1) r *= b;
    b *= b;
    e >>= 1;
  }
  return r;
}

/** Gaussian elimination using Rational */
function solveLinearSystem(A, B) {
  const n = A.length;
  const M = A.map(row => row.slice());
  const Y = B.slice();
  for (let col = 0; col < n; col++) {
    let pivot = col;
    while (pivot < n && M[pivot][col].isZero()) pivot++;
    if (pivot === n) throw new Error('Singular matrix (no pivot)');
    if (pivot !== col) {
      [M[col], M[pivot]] = [M[pivot], M[col]];
      [Y[col], Y[pivot]] = [Y[pivot], Y[col]];
    }
    for (let r = col + 1; r < n; r++) {
      const factor = M[r][col].div(M[col][col]);
      for (let c = col; c < n; c++) M[r][c] = M[r][c].sub(factor.mul(M[col][c]));
      Y[r] = Y[r].sub(factor.mul(Y[col]));
    }
  }
  const X = Array(n).fill(null).map(() => Rational.zero());
  for (let i = n - 1; i >= 0; i--) {
    let sum = Rational.zero();
    for (let j = i + 1; j < n; j++) sum = sum.add(M[i][j].mul(X[j]));
    const rhs = Y[i].sub(sum);
    X[i] = rhs.div(M[i][i]);
  }
  return X;
}

/** Main solver */
function main(jsonObj) {
  if (!jsonObj.keys) throw new Error('Invalid JSON: missing keys');
  const n = Number(jsonObj.keys.n);
  const k = Number(jsonObj.keys.k);
  if (!Number.isInteger(n) || !Number.isInteger(k)) throw new Error('Invalid keys.n or keys.k');

  const xs = [];
  const ys = [];
  for (const key of Object.keys(jsonObj)) {
    if (key === 'keys') continue;
    const xi = Number(key);
    if (!Number.isInteger(xi)) throw new Error('Invalid numeric key: ' + key);
    const entry = jsonObj[key];
    if (!entry || typeof entry.base !== 'string' || typeof entry.value !== 'string') {
      throw new Error('Invalid entry for key ' + key);
    }
    const yBig = parseBigIntInBase(entry.value, entry.base);
    xs.push(xi);
    ys.push(yBig);
  }

  if (xs.length < k) throw new Error('Not enough points provided (n < k)');

  const m = k - 1;
  const A = Array(k).fill(null).map(() => Array(k).fill(null));
  const B = Array(k).fill(null);
  for (let i = 0; i < k; i++) {
    const xi = xs[i];
    for (let j = 0; j <= m; j++) {
      const power = m - j;
      const val = powBigInt(BigInt(xi), power);
      A[i][j] = Rational.fromBigInt(val);
    }
    B[i] = Rational.fromBigInt(ys[i]);
  }

  const coeffs = solveLinearSystem(A, B);

  // print polynomial
  let polyParts = [];
  for (let i = 0; i < coeffs.length; i++) {
    const power = m - i;
    const coef = coeffs[i];
    const coefStr = coef.toString();
    const term = (power === 0) ? `${coefStr}` :
                 (power === 1) ? `${coefStr}*x` :
                 `${coefStr}*x^${power}`;
    polyParts.push(term);
  }
  console.log('Polynomial: P(x) = ' + polyParts.join(' + '));

  // verify all points
  for (let i = 0; i < xs.length; i++) {
    const xi = xs[i];
    let sum = Rational.zero();
    for (let j = 0; j < coeffs.length; j++) {
      const power = m - j;
      const px = Rational.fromBigInt(powBigInt(BigInt(xi), power));
      sum = sum.add(coeffs[j].mul(px));
    }
    const asInt = sum.toExactIntegerIfPossible();
    if (asInt !== null) {
      console.log(`Check: P(${xi}) = ${asInt.toString()} (expected ${ys[i].toString()})`);
    } else {
      console.log(`Check: P(${xi}) = ${sum.toString()} (expected ${ys[i].toString()})`);
    }
  }
}

/** ENTRY POINT: require filename arg */
if (process.argv.length < 3) {
  console.error('Usage: node solver.js <input.json>');
  process.exit(1);
}
const filename = process.argv[2];
let input;
try {
  input = fs.readFileSync(filename, 'utf8');
} catch (err) {
  console.error(`Failed to read file "${filename}": ${err.message}`);
  process.exit(1);
}
let jsonObj;
try {
  jsonObj = JSON.parse(input);
} catch (err) {
  console.error('Invalid JSON:', err.message);
  process.exit(1);
}
try {
  main(jsonObj);
} catch (err) {
  console.error('Error:', err.message);
  process.exit(1);
}
