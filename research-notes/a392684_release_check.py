"""Check published table identities and interval joins; does not replay packing proofs."""
from pathlib import Path
from hashlib import sha256
import json

ROOT = Path(__file__).resolve().parent
# The digests are printed in the linked proof notes, independently of these inputs.
TABLES = (
    ('units_176','units',3,176,191), ('units_192','units',32,192,351),
    ('digits_352','modular_pairs',3,352,383), ('digits_384','modular_pairs',8,384,511),
    ('digits_512','modular_pairs',32,512,959), ('medium_960','medium',7,960,1023),
    ('medium_1024','medium',32,1024,1535), ('cutoff_1536','stratified',340,1536,2**32-1),
)

def check():
    if not __debug__:
        raise RuntimeError('Run without -O; this checker uses assertions.')
    nxt, count = 176, 0
    for table, note, expected, lo, hi in TABLES:
        raw = (ROOT / f'a392684_{table}.json').read_bytes()
        digest = sha256(raw).hexdigest()
        assert f'`{digest}`' in (ROOT / f'a392684_{note}.md').read_text(encoding='utf-8'), table
        rows = json.loads(raw)
        assert len(rows) == expected and lo == nxt, table
        for row in rows:
            a,b = row[:2]
            assert type(a) is int and type(b) is int and nxt == a <= b <= hi, (table,a,b,nxt)
            nxt, count = b+1, count+1
        assert nxt == hi+1, table
    assert (nxt, count) == (2**32, 457)
    print('PASS: eight published SHA-256 digests; 457 consecutive integer bins, 176 through 4294967295.')

if __name__ == '__main__':
    check()
