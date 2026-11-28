#!/usr/bin/env python3
"""Orchestrator (verifier repairs): the session's second version of the repaired verifier = the subagent's first
version + eight lines of the session (a reserved archive name is refused in any letter case), by two exact
replacements, each of which must apply exactly once. The session first ran these same replacements as an inline
command at 14:02 GMT on 2026-11-28; this file holds them as a script, and its output was compared with the file made
then (byte-identical). usage: python3 -I make_v2_verifier.py <first version> <out (must not exist)>"""
import hashlib, os, sys
src, out = sys.argv[1:3]
assert not os.path.exists(out)
t = open(src, encoding='utf-8').read()
assert hashlib.sha256(t.encode()).hexdigest() == 'c45de9bf5c7411483f7e78312cdb9070287700cf56b081257e6bd57f4899f595'
reps = [
 ("# directory is created, anything is built or regenerated, or any evidence is written; a refusal exits 2.\n",
  "# directory is created, anything is built or regenerated, or any evidence is written; a refusal exits 2.\n"
  "# A reserved name is refused in any letter case (on a case-insensitive volume another spelling is the same name).\n"),
 ("    refuse(f'{dest!r} already exists (file, directory or symlink); choose a genuinely new destination')\n"
  "print(resolved)\n",
  "    refuse(f'{dest!r} already exists (file, directory or symlink); choose a genuinely new destination')\n"
  "# A reserved name is refused in any letter case: on a case-insensitive volume another spelling is the same name,\n"
  "# and where the reserved directory does not exist neither the comparison by spelling above nor R1 recognises it.\n"
  "folded = os.path.relpath(resolved, root).casefold()\n"
  "for name in historical:\n"
  "    if folded == name.casefold() or folded.startswith(name.casefold() + os.sep):\n"
  "        refuse(f'{dest!r} resolves to {resolved}, the reserved archive name {name} in another letter case or a '\n"
  "               'path beneath it; these archives are preserved byte-for-byte')\n"
  "print(resolved)\n"),
]
for old, new in reps:
    assert t.count(old) == 1, old[:50]
    t = t.replace(old, new)
open(out, 'x', encoding='utf-8').write(t)
print('written: %d lines, sha256 %s' % (t.count('\n'), hashlib.sha256(t.encode()).hexdigest()))
