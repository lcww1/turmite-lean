#!/usr/bin/env python3
"""Orchestrator: apply exact, single-occurrence replacements to one of my own scratch texts.
Usage: python3 -I edit_once.py <file> <edits file>   (edits file: blocks  <<<OLD / text / === / text / >>>END)"""
import re, sys
path, edits = sys.argv[1], open(sys.argv[2], encoding='utf-8').read()
t = open(path, encoding='utf-8').read()
blocks = re.findall(r'<<<OLD\n(.*?)\n===\n(.*?)\n>>>END', edits, flags=re.S)
assert blocks, 'no edit block'
for old, new in blocks:
    assert t.count(old) == 1, ('occurrences %d of: ' % t.count(old)) + old[:70]
    t = t.replace(old, new)
open(path, 'w', encoding='utf-8').write(t)
print('%s: %d edits applied; now %d lines, %d bytes' % (path.rsplit('/', 1)[-1], len(blocks), t.count('\n'), len(t.encode())))
