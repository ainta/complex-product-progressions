"""Check theorem coverage, permitted axiom reports and the optional Lean replay log."""
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent
MODULES = ('PrimeCoordinates', 'CubeDimension', 'ComplexInterval', 'RowMax',
           'RowScore', 'RowSelection', 'SparseRank',
           'WeightedRank', 'LocalDiscriminant', 'FiniteTails')
EXPECTED = {'Progression.complex_interval_bound', 'Progression.row_max_bound',
            'Progression.sparse_rank_bound', 'Progression.weighted_rank_bound',
            'Progression.local_discriminant_bound', 'Progression.finite_row_tail'}
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def fail(message):
    raise SystemExit(message)


def check(axiom_file, replay_file=None):
    public = set()
    for name in MODULES:
        text = (ROOT / (name + '.lean')).read_text()
        if re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b', text):
            fail('Unexpected proof shortcut or declaration in ' + name)
        names = re.findall(r'^(?:@\[[^\]]+\]\s+)?theorem\s+(\w+)', text, re.M)
        prefix = 'Progression.Rows.' if name in {'RowScore','RowSelection'} else 'Progression.'
        public.update(prefix + n for n in names)
    if len(public) != 17 or not EXPECTED <= public:
        fail('Unexpected public theorem inventory')
    log = Path(axiom_file).read_text()
    if re.search(r'warning:|error:|sorryAx', log, re.I):
        fail('The Lean audit reported a problem')
    found = {}
    for name, axioms in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log):
        if name in found:
            fail('Duplicate report for ' + name)
        terms = {x.strip() for x in axioms.split(',') if x.strip()}
        if not terms <= ALLOWED:
            fail('Unexpected axiom for ' + name)
        found[name] = terms
    if set(found) != public:
        fail('The log and the public theorem inventory disagree')
    print('Axioms checked for all 17 public theorems, including the six audited bounds.')
    print('Allowed axioms: ' + ', '.join(sorted(ALLOWED)) + '.')
    if replay_file:
        log = Path(replay_file).read_text()
        seen = re.findall(r'^replaying\s+(\S+)\s*$', log, re.M)
        if set(seen) != set(MODULES) or len(seen) != len(MODULES) or 'problem in' in log:
            fail('Kernel replay log does not cover the ten modules exactly once')
        print('Kernel replay recorded for each of the ten proof modules.')


if __name__ == '__main__':
    if len(sys.argv) not in (2, 3):
        fail('Pass an axiom log and, optionally, a kernel replay log.')
    check(*sys.argv[1:])
