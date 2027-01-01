"""Index a Lean 4.34.1 export and check the roots, dependency graph and strict Nanoda result."""
import hashlib, json, re
from array import array
from collections import Counter
from pathlib import Path
import sys

def audit(directory):
    if not __debug__: raise RuntimeError("Run without -O")
    d = Path(directory)
    roots = (d/'roots.txt').read_text().splitlines()
    src = d/'proofs.ndjson'
    names, nodes, links, refs = [''], array('I',[0]), array('I'), {}
    rows, digest = {}, hashlib.sha256()

    def add(k, rec, cluster=()):
        n = names[rec['name']]
        assert n not in rows and not rec.get('isUnsafe') and rec.get('safety','safe')=='safe', n
        deps = set(cluster)
        ids = [rec['type']] + [r['rhs'] for r in rec.get('rules',[])]
        if k in ('thm','opaque','def'):
            assert isinstance(rec['value'],int), n
            ids.append(rec['value'])
        seen = set()
        while ids:
            i = ids.pop()
            if i in seen: continue
            seen.add(i)
            deps.update(refs.get(i,()))
            ids.extend(links[nodes[i]:nodes[i+1]])
        if k == 'quot': deps.update(('Eq','Quot','Quot.mk','Quot.ind','Quot.lift'))
        deps.discard(n)
        rows[n] = (k, line_number, deps, rec.get('value'),rec['type'])

    with src.open('rb') as f:
        for line_number, line in enumerate(f,1):
            digest.update(line)
            x = json.loads(line)
            if 'in' in x:
                assert x['in'] == len(names)
                part = x.get('str',x.get('num'))
                base = names[part['pre']]
                names.append((base+'.' if base else '')+str(part.get('str',part.get('i'))))
            elif 'ie' in x:
                i=x.pop('ie')
                assert i+1 == len(nodes)
                (kind,v), = x.items()
                if kind=='const': refs[i]=(names[v['name']],)
                elif kind=='proj':
                    refs[i]=(names[v['typeName']],)
                    links.append(v['struct'])
                elif kind=='natVal': refs[i]=('Nat',)
                elif kind=='strVal': refs[i]=('String.ofList','Char.ofNat')
                elif kind=='app': links.extend((v['fn'],v['arg']))
                elif kind in ('lam','forallE'): links.extend((v['type'],v['body']))
                elif kind=='letE': links.extend((v['type'],v['value'],v['body']))
                else: assert kind in ('sort','bvar'), kind
                nodes.append(len(links))
            elif 'il' in x: continue
            elif 'meta' in x:
                assert line_number==1
                meta=x['meta']
                assert meta['format']['version']=='3.1.0' and meta['lean']['version']=='4.34.1'
            elif 'inductive' in x:
                ind=x['inductive']
                group=[(k,r) for k,field in [('inductive','types'),('ctor','ctors'),('rec','recs')] for r in ind[field]]
                members={names[r['name']] for k,r in group}
                for k,r in group: add(k,r,members)
            else:
                (k,r), = x.items()
                assert k in ('def','thm','opaque','axiom','quot'),k
                add(k,r)

    def closure(seed):
        seen, todo = set(), list(seed)
        while todo:
            n=todo.pop()
            if n in seen: continue
            seen.add(n)
            todo.extend(rows[n][2])
        return seen
    missing = set(roots)-rows.keys()
    assert len(set(roots))==len(roots)>0 and not missing,sorted(missing)[:10]
    assert all(rows[n][3] is not None for n in roots)
    assert closure(roots)==set(rows)
    axioms=sorted(n for n,r in rows.items() if r[0]=='axiom')
    assert axioms==sorted(['propext','Classical.choice','Quot.sound']),axioms
    log=(d/'nanoda.log').read_text()
    assert log.strip()==f"Checked {len(rows)} declarations with no errors",log[:200]
    assert (d/'nanoda.err').stat().st_size==0
    policy=json.loads((d/'strict.json').read_text())
    assert sorted(policy['permitted_axioms'])==axioms and policy['unpermitted_axiom_hard_error'] and not policy['unsafe_permit_all_axioms']
    text=(d/'statements.txt').read_text()
    assert all(('theorem '+n) in text for n in policy['pp_declars'])
    assert all(('axiom '+n) in text for n in axioms)
    out=['name\tkind\tline\tbody\ttype']
    for n in roots:
        k,ln,_,body,ty=rows[n]
        out.append(f'{n}\t{k}\t{ln}\t{body}\t{ty}')
    (d/'roots.tsv').write_text('\n'.join(out)+'\n')
    p='TurmiteLean.Redraw.Probability.'
    scopes={}
    statements={}
    for block in text.split('theorem ')[1:]:
        name=block.split()[0].split('.{')[0]
        assert name not in statements and ' :' in block,name
        statements[name]=block
    assert set(policy['pp_declars']) <= set(statements)
    for st in ('Net','Warp'):
        assert rows[p+'Bias.'+st][0]=='inductive'
    for key in ('rangeUnequal','rangeAnyBias','subcriticalDecay'):
        block=statements[p+'Bias.'+key]
        for missing in ('Turning','Exploration','Susceptible','TwoPoint','Discount','toll'):
            assert p+'Bias.'+missing not in block
        if key=='subcriticalDecay':
            assert 'MeasureTheory.IsProbabilityMeasure' in block and 'Bias.taxicab' in block and p+'Bias.bondLaw' in block and 'Percolation.Joined' in block and 'Highways.Word' not in block
        else:
            assert p+'Bias.countAt' in block and p+'Bias.chance' in block and 'Redraw.Both' in block
        assert p+'Bias.twentyFive' not in closure([p+'Bias.'+key])
    for st in ('Short','Via'):
        assert rows[p+'Bias.'+st][0]=='inductive'
    for key in ('rangeThird','rangeStrongBias','rangeFromTwoPoint'):
        block=statements[p+'Bias.'+key]
        for missing in ('Turning','Exploration','Susceptible'):
            assert p+'Bias.'+missing not in block
        assert (p+'Bias.TwoPoint' in block)==(key=='rangeFromTwoPoint')
        assert p+'Bias.countAt' in block and p+'Bias.chance' in block
    for st in ('Ended','Simple'):
        assert rows[p+'Bias.'+st][0]=='inductive'
    for key in ('quietActual','rangeFromExploration'):
        block=statements[p+'Bias.'+key]
        assert p+'Bias.Turning' not in block
        if key=='rangeFromExploration':assert p+'Bias.Exploration' in block
    forbidden={p+'Harris',p+'Square.Nonpercolation',p+'Square.recurrence_on_grid',p+'via_clusters',p+'Square.reduce_to_grid','sorryAx'}
    assert not forbidden.intersection(rows)
    for n in policy['pp_declars']:
        deps=closure([n])

        checks={
          'rangeUnequal':['Bias.rangeAnyBias','Bias.rangeFromTwoPoint','Bias.subcriticalDecay','Bias.planarTurning','Bias.explorationOfTwoPoint','Bias.quietRings','Bias.innerRedraw','Bias.twoPointBiased','Bias.dualBarrier','Bias.finiteDiscount'],
          'subcriticalDecay':['Bias.finiteDiscount','Bias.decayOfDiscount','Bias.liftBound','Bias.cylinderAv','Bias.stepDecay','Bias.uniformToll','Bias.avAvoid','Bias.gatewayExit','Bias.avIndep','Bias.contraction','Bias.warpToll'],
          'finiteDiscount':['Bias.commonScale','Bias.areaSlope','Bias.blockMean','Bias.perimeterBound','Bias.fringeSize','Bias.avDeriv','Bias.copySeed','Bias.amplifyFailure','Bias.highArm','Bias.dualBarrier','Bias.avOrder','Bias.avFlip','Bias.spinMean','Bias.sideBound','Bias.sharpSlope','Bias.pivotOutlet','Bias.safeFactor','Bias.mergeGain','Bias.hitFringe','Bias.countOverlaps','Bias.blockSlope','Bias.areaImpossible'],
          'dualBarrier':['Bias.innerJump','Bias.dualAlong','Bias.zigzag','Bias.exteriorJump','Bias.pathFlux','Bias.oneRay','Bias.orderPreserved'],
          'rangeFromTwoPoint':['Bias.explorationOfTwoPoint','Bias.planarTurning','Bias.rangeFromExploration','Bias.weightIntegrable','Bias.freshCover','Bias.seedBound','Bias.farWeight','Bias.remember','Bias.graftInside','Bias.oneLapCost','Bias.exponentialMoment','Bias.weightStep','Bias.innerRedraw'],
          'rangeStrongBias':['Bias.rangeFromTwoPoint','Bias.twoPointSmall','Bias.stretch','Bias.separateBonds','Bias.twentyFive','Bias.noSquare','Bias.noReverse','Bias.fixedPrefix','Bias.pathChance'],
          'rangeThird':['Bias.rangeStrongBias','Bias.twentyFive','Bias.twoPointSmall','Bias.innerRedraw','Bias.planarTurning'],
          'signedTurnIdentity':['Bias.telescoping','Bias.arcLedger','Bias.readIdentity','Bias.atMostTwo','Bias.finish','Bias.different','Bias.unlock','Bias.actualLap','Bias.byCell'],
          'fourTurns':['Bias.outwardBearing','Bias.inwardBearing','Bias.endCorrection','Bias.offTrace','Bias.turnsAlong','Bias.gateBend','Bias.secantSum','Bias.flatSquare','Bias.closeSector','Bias.gateUnique','Bias.highGate'],
          'fourAttained':['Bias.witnessEnds','Bias.tickZ','Bias.witnessBoard','Bias.rect'],
          'lapBound':['Bias.suffixBound','Bias.borderCell','Bias.nextBox','Bias.outGate','Bias.lastGate','Bias.fourTurns'],
          'planarTurning':['Bias.signedTurnIdentity','Bias.summedTurns','Bias.lapBound','Bias.lapDiff','Bias.fourTurns'],
          'quietActual':['Bias.planarTurning','Bias.ringMGF','Bias.quietRings'],
          'rangeFromExploration':['Bias.rangeRedraw','Bias.planarTurning','Bias.signedTurnIdentity','Bias.fourTurns','Bias.innerRedraw','Bias.Exploration','Bias.departuresBound'],
          'innerRedraw':['Bias.innerAll','Bias.fill','Bias.feedTail','Bias.poorBound','Bias.account','Bias.unlock','Bias.actualLap','Bias.target','Bias.weatherSplit','Bias.capitalMean','Bias.fairBet','Home.fresh_draw','Ports.Strip.edited_half_plane'],
          'unboundedReads':['Bias.innerRedraw'],
          'decidedInside':['Bias.firstExit','Bias.track'],
          'ringMGF':['Bias.fullGain','Bias.unexposed','Bias.firstOnly','Bias.extendGain','Bias.tiltExists','Bias.oneDraw','Bias.weatherSplit'],
          'quietRings':['Bias.ringMGF','Bias.squeeze','Bias.turnSum','Bias.boxBudget','Bias.rimCard','Bias.chooseHeight','Bias.errors'],
          'rangeRedraw':['Bias.innerRedraw','Bias.quietRings','Bias.outerEstimate','Bias.exterior','Bias.Turning','Bias.Exploration','Bias.departuresBound','Bias.crossingCost','Bias.leaveRim','Bias.firstExit','Bias.inBox'],

          'rangeFromEstimates':['Bias.innerAll','Bias.fill','Bias.boxes','Bias.radiusTail','Bias.logarithmic'],
          'physicalSigned':['Bias.roundedClock','Bias.quarter'],
          'dateLimit':['Bias.dateBound','Bias.dateCS','Bias.decay','Bias.decreasing','Bias.convexReturn','Bias.sparseWeight','Locks.backwards_balance','Escape.positive_escape'],
          'densityBox':['Bias.smallCount','Bias.densityDyadic','Locks.budget'],
          'qualifyingHalf':['Bias.aboveHalf','Bias.balancedHalf','Locks.in_density','Bias.cut','Bias.unread','Bias.switchOther','Bias.pairIntegral','Bias.acrossMP','Bias.extra','Bias.halfReward','Bias.onePort','Bias.joint','Locks.forecasts','Home.fresh_draw'],
          'halfMean':['Bias.halfLedger','Bias.unbiased','Bias.noiseMean','Bias.cutRefund','Bias.adverse'],

          'radiusTail':['Bias.squeeze','Bias.quiet','Bias.exterior','Bias.rare','Bias.startCost'],
          'roundedClock':['Bias.clockError','Bias.sumDistance'],
          'logarithmic':['Bias.ultimately'],
          'fill':['Bias.ultimately','Bias.inner'],
          'clusterStep':['Bias.coverCost'],

          'smallCount':['Bias.sparseWeight','Locks.budget','Home.balance','Escape.green'],
          'twoThirds':['Bias.improved','Bias.reward','Bias.released','Bias.nextHeld',
                       'Bias.roundTrip','Locks.small_noise','Locks.quickEdge','Home.fresh_draw',
                       'Ports.Strip.edited_half_plane']}
        for key in checks.get(n.split('.')[-1],[]):
            assert p+key in deps,(n,key)
        if n.endswith(".physicalSigned"): assert "ProbabilityTheory.strong_law_ae_real" in deps
        if n.split('.')[-1] in ('quietActual','planarTurning','signedTurnIdentity','fourTurns'):
            assert p+'Bias.Exploration' not in deps
        scopes[n]=dict(declarations=len(deps),axioms=sorted(deps.intersection(axioms)))
    report=dict(meta=meta,sha256=digest.hexdigest(),bytes=src.stat().st_size,lines=line_number,
                requested=len(roots),bodies=len(out)-1,closure=len(rows),axioms=axioms,
                excluded=sorted(forbidden),
                kinds=dict(Counter(r[0] for r in rows.values())),principal=scopes)
    (d/'audit.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
    print(f"{len(roots)} roots with bodies, {len(rows)} declarations in the exact closure. Checked statements and dependency exclusions.")
    return rows

if __name__=='__main__': audit(sys.argv[1] if len(sys.argv)>1 else '.')
