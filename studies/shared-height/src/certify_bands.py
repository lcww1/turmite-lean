from certify import *
def make():
    seq,M,C,O,E,H=data()
    import re
    mods=(base/'steps').read_text().split()
    end={m:int(re.findall('def snap([0-9]+)',(base/(m+'.lean')).read_text())[-1]) for m in mods}
    names=[]
    for (k,p),spans in sorted(M.items(), key=lambda a:E[a[0]]):
        d=k-1;name=f'Band{k}x{p}';last=E[k,p]
        need=next(m for m in mods if end[m]>=last)
        names.append((need,name))
        s=header(need+'\nimport Intervals')
        short=[(a,b) for a,b,w in spans if w==0]
        if short:
            lo=short[0][0];hi=short[-1][1]
            assert all(a==v+1 for (u,v),(a,b) in zip(short,short[1:]))
            rel=f'({lo} ≤ t ∧ t ≤ {hi})'
        else:rel='False'
        fn=f'span{k}x{p}'
        s+=f'theorem {fn} (t : ℕ) : WindowOK {d} {p} t {rel} := by\n'
        for a,b,w in spans:
            s+=f'  by_cases m{b} : t ≤ {b}\n'
            s+=f'  · exact {"ordinary" if w else "short"} (a:={a}) (by omega) m{b} at{a} at{b} (by omega) (by decide +kernel)\n'
        s+=f'  exact finalSpan (a:={last}) (by omega) at{last} (by omega) (by decide +kernel)\n\n'
        if not short:s=s.replace('(by omega) (by decide +kernel)','(fun h => h) (by decide +kernel)')
        events=[z for z in C if (k,p)==z[1:3]]
        for t,u,v,j,*cost in events:
            counts=', '.join(map(str,[j]+cost[:6]))
            s+=f"""theorem case{t} : critical {d} {p} {t} ∧
    summary {d} {p} {t} = ⟨{counts}⟩ := by
  refine ⟨⟨({fn} {t}).2.1.mpr (by decide +kernel), ?_⟩,?_⟩
  · exact rise (t:={t}) at{t-1} at{t} (by decide +kernel)
  · rw [inspect_eq at{t}]; decide +kernel

"""
        dates=[e[0] for e in events]
        claim=' ∨ '.join(f't = {z}' for z in dates) or 'False'
        s+=f'theorem events{k}x{p} (t : ℕ) : critical {d} {p} t ↔ {claim} := by\n'
        if not short:
            s+=f'  simp only [critical,({fn} t).2.1,false_and]\n'
        else:
            s+=f'  constructor\n  · rintro ⟨g,h⟩\n    obtain ⟨x,y⟩ := ({fn} t).2.1.mp g\n'
            for i,t in enumerate(dates):
                lastT=dates[i+1]-1 if i+1<len(dates) else hi
                s+=f'    by_cases e{i} : t = {t}\n    · exact '+('Or.inr ('*i)+(f'Or.inl e{i}' if i+1<len(dates) else f'e{i}')+')'*i+'\n'
                if i+1<len(dates):
                    s+=f'    by_cases b{i} : t ≤ {lastT}\n    · exact (flat (d:={d}) (p:={p}) (a:={t}) (by omega) b{i} at{t} at{lastT} (by decide +kernel) h).elim\n'
                else:
                    s+=f'    exact (flat (d:={d}) (p:={p}) (a:={t}) (by omega) y at{t} at{lastT} (by decide +kernel) h).elim\n'
            s+='  · rintro ('+'|'.join('rfl' for z in dates)+')\n'
            s+=''.join(f'    · exact case{t}.1\n' for t in dates)
        (base/(name+'.lean')).write_text(s+'\n'+finish())
    (base/'bands').write_text(''.join(k+' '+v+'\n' for k,v in names))
if __name__=='__main__':make()
