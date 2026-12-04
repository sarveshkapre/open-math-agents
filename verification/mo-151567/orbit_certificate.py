"""Generate the finite transition witnesses used in the Golay calculation."""
import json
from pathlib import Path

from golay import orbit_levels


def main():
    rows = []
    leaves = orbit_levels(rows)
    certificate = {'transitions': rows, 'leaves': [m for m, _, _ in leaves]}
    out = Path(__file__).with_name('orbit-certificate.json')
    out.write_text(json.dumps(certificate, separators=(',', ':')) + '\n')
    print(len(rows), 'nonterminal representatives;', sum(len(edges) for _, edges in rows),
          'certified transitions;', len(leaves), 'terminal representatives')


if __name__ == '__main__':
    main()
