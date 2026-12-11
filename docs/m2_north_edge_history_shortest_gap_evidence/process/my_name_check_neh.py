#!/usr/bin/env python3
"""Orchestrator (neh, the north-edge history criterion at the shortest strict gap): read-only name check of placed texts. Every
back-quoted token of a text that looks like a file or folder name (it holds a slash, a star or one of the listed
extensions) is resolved (a) against the milestone's new paths (a list file, one repository-relative path per line):
the token is a whole path, a suffix of a path at a slash boundary, a folder on the way to a path, or — with a star
or <...> placeholder in it — a pattern matching such a suffix; (b) failing that, against the tracked paths of HEAD
(`git ls-tree -r --name-only HEAD`, names only), in the same ways. Prints counts per text and every token that
resolves in neither. Reads only; starts one git process; displays no file content beyond the tokens themselves.
usage: python3 -I my_name_check_neh.py <list of new paths> <text> [<text> ...]"""
import fnmatch, re, subprocess, sys

REPO = '/Users/liamwelsh/Claude/turmite-lean'
EXT = ('.txt', '.md', '.py', '.sh', '.lean', '.json', '.tsv', '.sha256', '.olean', '.ilean', '.ndjson', '.toml',
       '.jsonl', '.export')
new = [l.rstrip('\n') for l in open(sys.argv[1], encoding='utf-8') if l.strip()]
tracked = subprocess.run(['git', '-C', REPO, '--no-optional-locks', 'ls-tree', '-r', '--name-only', 'HEAD'],
                         capture_output=True, text=True, check=True).stdout.split('\n')
tracked = [t for t in tracked if t]


def index(paths):
    suffixes, folders = set(), set()
    for p in paths:
        parts = p.split('/')
        for i in range(len(parts)):
            suffixes.add('/'.join(parts[i:]))
        for i in range(len(parts) - 1):
            for j in range(i + 1, len(parts)):
                folders.add('/'.join(parts[i:j]))
    return suffixes, folders


new_s, new_f = index(new)
tr_s, tr_f = index(tracked)


def resolve(tok, suffixes, folders):
    t = tok.rstrip('/')
    if t.startswith('./'):
        t = t[2:]
    if '*' in t or '<' in t:
        pat = re.sub(r'<[^>]*>', '*', t)
        return any(fnmatch.fnmatchcase(s, pat) for s in suffixes) or any(fnmatch.fnmatchcase(s, pat) for s in folders)
    return t in suffixes or t in folders


for text in sys.argv[2:]:
    body = open(text, encoding='utf-8').read()
    toks = []
    for m in re.finditer(r'`([^`\n]+)`', body):
        t = m.group(1).strip()
        if ' ' in t or not re.fullmatch(r'[A-Za-z0-9_.*<>/~-]+', t):
            continue
        if '/' in t or '*' in t or t.endswith(EXT):
            toks.append(t)
    uniq = sorted(set(toks))
    in_new = [t for t in uniq if resolve(t, new_s, new_f)]
    in_tracked = [t for t in uniq if t not in in_new and resolve(t, tr_s, tr_f)]
    rest = [t for t in uniq if t not in in_new and t not in in_tracked]
    print('%s: name-like tokens %d (distinct %d) | among the new paths %d | among the tracked paths only %d | '
          'unresolved %d' % (text.rsplit('/', 1)[-1], len(toks), len(uniq), len(in_new), len(in_tracked), len(rest)))
    for t in in_tracked:
        print('   tracked: %s' % t)
    for t in rest:
        print('   UNRESOLVED: %s' % t)
