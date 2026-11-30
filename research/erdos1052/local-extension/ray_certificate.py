"""Emit independently Lean-checkable successor layers for 2,257-smooth shifts."""
import argparse
import subprocess
from pathlib import Path
from functools import cache
from math import isqrt
import re


def small_primes(limit):
    sieve = bytearray([1]) * (limit + 1)
    for n in range(2, isqrt(limit) + 1):
        if sieve[n]:
            for multiple in range(n * n, limit + 1, n):
                sieve[multiple] = 0
    return [n for n in range(2, limit + 1) if sieve[n]]


PRIMES = small_primes(10000)

def exponent_limit(base, root, cap):
    n, product = 0, root
    while product <= cap + 1:
        n += 1
        product *= base
    return n

@cache
def proper_divisor(value):
    for divisor in PRIMES:
        if divisor * divisor > value:
            return 0
        if value % divisor == 0:
            return divisor
    try:
        output = subprocess.check_output(['factor', str(value)], timeout=2, text=True)
    except (OSError, subprocess.SubprocessError):
        return 0
    return next((p for p in map(int, re.findall(r'\d+', output.partition(':')[2]))
                 if 1 < p < value and value % p == 0), 0)

def layer(root, cap):
    K, J = (exponent_limit(base, root, cap) for base in (2, 257))
    kept, rows = set(), []
    for j in range(J):
        row = []
        for k in range(K):
            value = (257 ** j * root << k) - 1
            divisor = proper_divisor(value) if value <= cap else 0
            if value <= cap and not divisor:
                kept.add(value)
            row.append(divisor)
        rows.append(row)
    return kept, rows, K, J

def generate(bits, root, output):
    cap = 2 ** bits
    parents = [root]
    ns = output.stem
    lines = ['import PrimeRaySmoothStep', '', 'namespace ' + ns, 'open PrimeRay1783Cut (NoFactor)',
             'set_option maxRecDepth 20000', 'set_option maxHeartbeats 4000000',
             f'def layer0 : List Nat := [{root}]']
    d = 0
    while parents:
        records = [(a, layer(a, cap)) for a in parents]
        children = sorted(set().union(*(r[0] for _, r in records)))
        lines.append(f'def layer{d+1} : List Nat := {children}')
        for a, (_, rows, K, J) in records:
            tag = f'{d}_{a}'
            lines.extend([f'private def w{tag} : List (List Nat) := {rows}',
                          f'private theorem s{tag} {{p k j : Nat}} (eq : p+1=2^k*257^j*{a})',
                          f'    (le : p≤{cap}) (prime : NoFactor p) : p∈layer{d+1} := by',
                          f'  apply PrimeRaySmoothStep.step (K:={K}) (J:={J}) _',
                          f'    (fun k j => ((w{tag})[j]!).getD k 0) eq le (by decide) (by decide) _ prime',
                          '  decide +kernel'])
        lines.extend([f'theorem advance{d} {{a p k j : Nat}} (ha : a∈layer{d})',
                      f'    (eq : p+1=2^k*257^j*a) (le : p≤{cap}) (hp : NoFactor p) : p∈layer{d+1} := by',
                      f'  simp only [layer{d}, List.mem_cons, List.not_mem_nil, or_false] at ha',
                      '  rcases ha with ' + ' | '.join(['rfl'] * len(parents))])
        lines += [f'  · exact s{d}_{a} eq le hp' for a in parents]
        print(d, len(parents), len(children), flush=True)
        d += 1
        parents = children
    lines.extend([f'theorem escape (p k j : Nat → Nat) (start : p 0={root})',
                  f'    (eq : ∀i, i<{d} → p (i+1)+1=2^(k i)*257^(j i)*p i)',
                  f'    (hp : ∀i, i<{d} → NoFactor (p (i+1))) :',
                  f'    ∃i, i<{d} ∧ {cap}<p (i+1) := by',
                  f'  by_cases h : ∃i, i<{d} ∧ {cap}<p (i+1)',
                  '  · exact h','  · exfalso',
                  f'    have le (i) (hi : i<{d}) : p (i+1)≤{cap} := Nat.le_of_not_gt (fun gt => h ⟨i,hi,gt⟩)',
                  '    have h0 : p 0∈layer0 := by simp [start, layer0]'])
    for i in range(d):
        lines.append(f'    have h{i+1} := advance{i} h{i} (eq {i} (by decide)) (le {i} (by decide)) (hp {i} (by decide))')
    lines.extend([f'    exact List.not_mem_nil h{d}', '#print axioms escape', 'end ' + ns])
    output.write_text('\n'.join(lines)+'\n')

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('bits', type=int)
    parser.add_argument('root', type=int)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    if args.root < 5 or args.root % 2 == 0 or args.bits < 1:
        parser.error('use an odd root ≥5 and a positive bit bound')
    if not re.fullmatch(r'[A-Z][A-Za-z0-9_]*[.]lean', args.output.name):
        parser.error('use a Lean module filename beginning with an uppercase letter')
    generate(args.bits, args.root, args.output)
