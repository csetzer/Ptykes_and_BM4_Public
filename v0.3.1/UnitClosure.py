from pathlib import Path
import re
import sys

unit = Path(sys.argv[1])
roots = [
    'XiTailCheck', 'XiTailUpperCheck', 'XiTailSequentialUpperCheck',
    'XiTailParserCheck', 'XiTailBridgeCheck', 'XiTailLPOCheck', 'BM4AllCheck',
]
import_pattern = re.compile(r'\bimport\s+([A-Za-z][A-Za-z0-9_]*)')

def closure(root):
    pending = [root]
    seen = set()
    while pending:
        module = pending.pop()
        if module in seen:
            continue
        seen.add(module)
        path = unit / f'{module}.seg'
        source = '\n'.join(line.split('--', 1)[0] for line in path.read_text().splitlines())
        pending.extend(import_pattern.findall(source))
    return seen

union = set()
for root in roots:
    modules = closure(root)
    union.update(modules)
    print(f'{root}: {len(modules)} sources')
print(f'Total: {len(union)} sources')
Path(sys.argv[2]).write_text(''.join(f'Unit/{m}.seg\n' for m in sorted(union)))
