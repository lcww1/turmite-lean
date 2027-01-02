"""Eight independent fail-closed controls on disposable input copies."""
from pathlib import Path
import json, os, subprocess, shutil

def controls(d, nanoda):
    if not __debug__: raise RuntimeError("Run without -O")
    d=Path(d)
    policy=json.loads((d/'strict.json').read_text())
    targets=['TurmiteLean.Redraw.Probability.Rate.pivotal', 'TurmiteLean.Redraw.Probability.Rate.reversal', 'TurmiteLean.Redraw.Probability.Rate.exponential', 'TurmiteLean.Redraw.Probability.Rate.zeroRate', 'TurmiteLean.Redraw.Probability.Rate.actualClock', 'TurmiteLean.Redraw.Probability.Rate.stationaryCriterion', 'TurmiteLean.Redraw.Probability.Rate.failureLaw']
    out=[]
    for test in ['forbid_choice',*targets]:
        cfg=dict(policy)
        if test=='forbid_choice':
            cfg['permitted_axioms']=[a for a in policy['permitted_axioms'] if a!='Classical.choice']
            out.append("Remove Classical.choice from the permitted axioms.")
        else:
            rows=[r.split('\t') for r in (d/'roots.tsv').read_text().splitlines() if r.startswith(test+'\t')]
            (n,kind,line,body,ty),=rows
            assert kind=='thm' and body!=ty
            cfg['export_file_path']='invalid.ndjson'
            with (d/'proofs.ndjson').open('rb') as src,(d/'invalid.ndjson').open('wb') as dst:
                for _ in range(int(line)-1): dst.write(next(src))
                rec=json.loads(next(src))
                assert rec['thm']['value']==int(body) and rec['thm']['type']==int(ty)
                rec['thm']['value']=int(ty)
                dst.write((json.dumps(rec,separators=(',',':'))+'\n').encode())
                shutil.copyfileobj(src,dst)
            out.append(f"{n} at line {line}. Replace body {body} with its statement {ty}.")
        cfg['pp_output_path']='control-statement.txt'
        (d/'control-statement.txt').write_text('')
        (d/'control.json').write_text(json.dumps(cfg))
        p=subprocess.run([nanoda,'control.json'],cwd=d,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        print(test,p.returncode,p.stdout[:470],flush=True)
        assert p.returncode!=0 and 'Checked ' not in p.stdout
        assert ('unpermitted axiom "Classical.choice"' in p.stdout if test=='forbid_choice'
                else 'self.def_eq(u, v)' in p.stdout),p.stdout[:400]
        out.append(f"Rejected (status {p.returncode}).")
        out.append(p.stdout.strip()[:900]+'\n')
        if test!='forbid_choice': (d/'invalid.ndjson').unlink()
    (d/'controls.log').write_text('\n'.join(out))
if __name__=='__main__': controls('.',os.environ['NANODA_BIN'])
