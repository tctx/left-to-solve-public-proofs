"""Close the residual cases from the trillion-index scan by ordinary-child constraints."""
import ast
from pathlib import Path
from ClosedConditionalMass import load_record,test
root=Path(__file__).resolve().parent
for j in (7478857,9829987,12604388,15514124):
    lines=(root/f'disjoint-trillion-{j}.log').read_text().splitlines()
    total={7478857:2,9829987:1760,12604388:13,15514124:0}[j]
    assert lines[0].startswith(f'rotation hits {total} ') and lines[-1].startswith(f'all {total} checked;')
    residual=ast.literal_eval(lines[-1].partition('remaining ')[2])
    assert len(residual)==(56 if j==9829987 else 0)
    for idx in residual:assert not test(load_record(j),idx)[0],idx
    print('D',j,'all',total,'filtered indices excluded')
