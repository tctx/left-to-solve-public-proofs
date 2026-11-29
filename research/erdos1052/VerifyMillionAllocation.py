"""Reproduce the repeat-257 allocation exclusion for indices 186 through one million.

Place AllocationWindowSweep.py and AllocationCascadeBatch.py beside this file.
Requires only Python's standard library. Choose --evidence PATH to preserve
per-stage logs and intermediate logical restrictions. With no path the helper
uses a temporary directory. An explicit --max-j allows a shorter test run.
"""
import argparse
import ast
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--max-j',type=int,default=1000000)
    parser.add_argument('--evidence',type=Path)
    args=parser.parse_args()
    if not 186<=args.max_j<=1000000:
        parser.error('--max-j must be between 186 and 1000000')
    here=Path(__file__).resolve().parent
    sweep=here/'AllocationWindowSweep.py'
    cascade=here/'AllocationCascadeBatch.py'
    with TemporaryDirectory() as tmp:
        out=Path(tmp) if args.evidence is None else args.evidence.resolve()
        out.mkdir(parents=True,exist_ok=True)
        def run(tag,source,arguments):
            log=out/(tag+'.log')
            with log.open('w') as f:
                subprocess.run([sys.executable,str(source),*map(str,arguments)],stdout=f,check=True)
            lines=log.read_text().splitlines()
            last=lines[-1] if lines else ''
            prefix='unresolved indices: '
            if not last.startswith(prefix):
                raise RuntimeError(f'incomplete replay at {tag}')
            result=ast.literal_eval(last[len(prefix):])
            if not isinstance(result,list) or any(type(k) is not int for k in result):
                raise RuntimeError(f'invalid branch list at {tag}')
            return result
        open1=run('01-first',sweep,['--lo',186,'--hi',args.max_j,'--limit',10**10,'--depth',22,
                                     '--covers',out/'first-cover.json'])
        print('First tier left',len(open1),'indices.',flush=True)
        if not open1:return finish(args.max_j)
        open2=run('02-second',sweep,['--limit',10**13,'--depth',35,'--indices',*open1,
                                      '--covers',out/'second-cover.json'])
        print('Second tier left',len(open2),'indices.',flush=True)
        if not open2:return finish(args.max_j)
        carry=run('03-restrictions',cascade,['--limit',10**13,'--depth',35,'--indices',*open2,
                                             '--out',out/'small-{j}.json'])
        if not set(carry)<=set(open2):
            raise RuntimeError('a surviving allocation was outside the requested indices')
        for j in carry:
            prior=out/f'small-{j}.json'
            for label,cutoff,depth in [('small',10**17,55),('large',10**19,75),('deep',10**22,80)]:
                nextfile=out/f'{label}-carry-{j}.json'
                remaining=run(f'04-{j}-{label}',cascade,['--limit',cutoff,'--depth',depth,
                             '--indices',j,'--carry',prior,'--out',nextfile])
                if not remaining:break
                if remaining!=[j]:raise RuntimeError(f'inconsistent carrier at {j}')
                prior=nextfile
            else:
                raise RuntimeError(f'unresolved index {j}')
        return finish(args.max_j)

def finish(top):
    print(f'Every allocation index from 186 through {top} is excluded.')

if __name__=='__main__':
    main()
