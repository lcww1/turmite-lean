"""Regenerate the 1,155 Lean modules from the December single-right campaign."""
import re

STEP = 983040
PACKAGE = 'TurmiteLean.Highways.SingleRight'
OPT='set_option maxHeartbeats 0\nset_option maxRecDepth 200000\n'


def must(ok, message):
    if not ok:
        raise ValueError(message)


def group_ranges(parts):
    # #quick_group requires at least two leaves. Change ...8+1 into ...7+2.
    pos=0
    while pos<parts:
        count=7 if parts-pos==9 else min(8,parts-pos)
        must(2<=count<=8,'singleton group')
        yield pos,pos+count
        pos+=count


def sources(row,geometry,ledger):
    """Use the study's transparent endpoints, group composition and exact blank join."""
    n=row['n'];off=geometry['offset'];size=row['rights'];count=row['segments']
    tag=f'Finite{n}';scope=PACKAGE+f'.Blank.Checked{n}'
    mod,ns=('Horizontal','Horizontal.') if geometry['horizontal'] else ('Observe','')
    rec=re.search(rf"⟨{n},{row['step']},⟨[^\n]+?\),?⟩",ledger)
    must(rec and rec[0].endswith(f"({row['dx']},{row['dy']})⟩"),'reading')
    for i in range(count):
        lo=i*STEP;hi=min(lo+STEP,size)
        prop=f'.lake/finite-input/{n}/{i}.txt' if i else ''
        named=f'srNamed{n}p{i}'
        text=(f'import {PACKAGE}.Grouping\n{OPT}#quick_part srRaw{n}p{i} {n-2} {off} "{prop}" 8192 {hi-lo}\n'
              f'#quick_name {named} srRaw{n}p{i}\n#print axioms {named}\n')
        yield 'part',f'{tag}.Part{i:03}',text,[named],dict(index=i,start=lo,end=hi,input_grid=prop or 'blank',
            end_grid=f'{named}._end',next_proposal=f'.lake/finite-input/{n}/{i+1}.txt' if i+1<count else '')
    spans=list(group_ranges(count))
    for g,(a,b) in enumerate(spans):
        imports=''.join(f'import {PACKAGE}.{tag}.Part{i:03}\n' for i in range(a,b))
        key=f'srGroup{n}p{g}'
        text=f'{imports}{OPT}#quick_group {key} srNamed{n}p {a} {b-a}\n#print axioms {key}\n'
        yield 'group',f'{tag}.Group{g:02}',text,[key],dict(index=g,start=a*STEP,end=min(size,b*STEP),first=a,limit=b)
    last=f'srNamed{n}p{count-1}._end'
    text=f'''import {PACKAGE}.{tag}.Part{count-1:03}
import {PACKAGE}.{mod}
import {PACKAGE}.Ledger
{OPT}
namespace {scope}
open KernelMachine
def reading : Compression.Reading :=
  {rec[0]}
theorem grid_ok : {last}.ok = true := by decide +kernel
theorem strip_ok :
    {ns}observe reading {geometry['span']} {off} (finish {n-2} {last}) = true := by
  decide +kernel
end {scope}
#print axioms {scope}.grid_ok
#print axioms {scope}.strip_ok
'''
    yield 'entrance',tag+'.Entrance',text,[scope+'.grid_ok',scope+'.strip_ok'],{}
    imports=''.join(f'import {PACKAGE}.{tag}.Group{g:02}\n' for g in range(len(spans)))
    text=f'''{imports}import {PACKAGE}.{tag}.Entrance
{OPT}
#join_quick srWhole{n} srGroup{n}p {len(spans)} {off}
namespace {scope}
open KernelMachine
theorem recorded : reading.Recorded :=
  {ns}confirm reading {off} {geometry['span']} {size} (by decide) srWhole{n} grid_ok strip_ok
theorem least :
    Highway (fun i => orbit (word {n-2}) ({row['step']}+i)) {row['period']} ({row['dx']},{row['dy']}) :=
  (reading.sound (by decide +kernel) recorded).2
end {scope}
#print axioms {scope}.recorded
#print axioms {scope}.least
'''
    yield 'join',f'Checked{n}',text,[scope+'.recorded',scope+'.least'],{}
    target=f'{PACKAGE}.Blank.christmasCase{n}'
    text=f'''import {PACKAGE}.Checked{n}
namespace {PACKAGE}.Blank
open Compression
theorem christmasCase{n} : HasPeriod ({n}-2) (56*{n}-52) := by
  exact ⟨_,_,Checked{n}.least⟩
end {PACKAGE}.Blank
#print axioms {target}
'''
    yield 'case',f'Case{n}',text,[target],{}
