"""Reproduce the finite exclusion. Keep AllocationDyadicSweep.py and
AllocationCascade.py in the same folder. Only temporary logs are written.
"""
from ast import literal_eval
from pathlib import Path
from subprocess import run
from sys import executable
from tempfile import TemporaryDirectory

source_dir = Path(__file__).resolve().parent

def survivors(name, script, options, scratch):
    log = scratch / (name + '.log')
    with log.open('w') as output:
        run([executable, source_dir / script, *map(str, options)], stdout=output, check=True)
    lines = log.read_text().splitlines()
    if not lines or not lines[-1].startswith('unresolved indices: '):
        raise RuntimeError(f'Missing result for {name}')
    remaining = literal_eval(lines[-1].partition(': ')[2])
    print(name, 'left', len(remaining), 'indices', flush=True)
    return remaining

with TemporaryDirectory() as temp:
    scratch = Path(temp)
    first = survivors('first sweep', 'AllocationDyadicSweep.py',
                      ['--lo', 186, '--hi', 65536, '--limit', 10**10, '--depth', 22], scratch)
    second = survivors('second sweep', 'AllocationDyadicSweep.py',
                       ['--indices', *first, '--limit', 10**13, '--depth', 35], scratch)
    assert second == [52670, 58450]
    for j in second:
        frontier = scratch / f'frontier-{j}.json'
        common = ['--indices', j]
        result = survivors(f'frontier {j}', 'AllocationCascade.py',
                           [*common, '--limit', 10**13, '--depth', 35, '--out', frontier], scratch)
        assert result == [j]
        result = survivors(f'final {j}', 'AllocationCascade.py',
                           [*common, '--limit', 10**17, '--depth', 55, '--carry', frontier], scratch)
        assert result == []
    print('Every allocation index from 186 through 65536 is excluded under the component assumptions.')
    print('Least possible remaining dyadic charge:', (257**65537).bit_length())
