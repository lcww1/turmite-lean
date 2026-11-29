#!/bin/sh
# Parity verification entry point (the parity-certificate, one-lap realisation, finite-rotor-support,
# return-induction, decision-domain, anchor-recovery, stored-arcs, curve-tracing, decision-anchor,
# curve-cache, fold-provenance, parity-input, request-schedule, reflection-symmetry, axis-exclusion,
# axis-zero, anchor-D-tracing, anchor-D-completion, mirror-orbit-compression, m6-prefix-reconstruction,
# m6-node5-companion-tracing, m6-node6-gamma3-reconstruction, m6-node6-transcript-correction,
# m6-node7-decision-contexts, m6-node8-exchange-sites, m6-node9-fossil-tracing, m6-node10-visitedness,
# m6-node11-target-parity, m6-target-state, m6-reentry-handoff, m6-adapted-tracer, m6-adapted-fold,
# m6-adapted-schedule, m6-two-stage, m6-input-packets, m6-adapter-chains, m6-packet-iteration,
# m6-captured-outcomes, m6-packet-existence, m6-semantic-adequacy, m6-request-localisation,
# m6-last-contact-parity, m6-certified-twin, m6-certificate-uniqueness, m6-reflection-changes,
# m6-finite-projection, m6-lawful-exploration, m6-finite-observations, m6-c2-criterion, m6-blank-replay,
# m6-curve-tracing, m6-companion-tracing, m6-c2-comparison, m6-c2-population, m6-c2-labels, m6-c2-recovery,
# m6-return-separation, m6-permitted-data-bridge, m6-corner-avoidance, m6-confined-duration, m6-finite-flux,
# m6-collision-constraints, m6-stage3-oc-witness, m6-stage3-residual-components,
# m6-stage5-residual-components, m6-stage7-residual-components, m6-stage9-residual-components,
# m6-stage11-residual-components, m6-stage13-residual-components, m6-stage13-zero-forcing,
# m6-stage13-reachability-exclusion, m2-growth-clock-integration, m2-plateau-reduction,
# m2-plateau-end-strip, m2-plateau-first-single-pass and m2-plateau-terminal-sliding milestones).
# Usage — the evidence destination is REQUIRED and must be genuinely new:
#     EVIDENCE=docs/<milestone>_evidence sh scripts/verify_parity.sh
# EVIDENCE is resolved against the repository root (dot segments, absolute paths and symlinks in existing
# parents are resolved); it must lie under docs/, must not be a historical evidence archive
# (docs/parity_certificate_evidence, docs/one_lap_realisation_evidence, docs/finite_rotor_support_evidence,
# docs/verification_path_check_evidence, docs/return_induction_evidence, docs/decision_domain_evidence,
# docs/anchor_recovery_evidence, docs/stored_arcs_evidence, docs/curve_tracing_evidence,
# docs/decision_anchor_evidence, docs/curve_cache_evidence, docs/fold_provenance_evidence,
# docs/parity_input_evidence, docs/request_schedule_evidence, docs/reflection_symmetry_evidence,
# docs/axis_exclusion_evidence, docs/axis_zero_evidence, docs/anchor_d_tracing_evidence,
# docs/anchor_d_completion_evidence, docs/mirror_orbit_compression_evidence,
# docs/m6_prefix_reconstruction_evidence, docs/m6_node5_companion_tracing_evidence,
# docs/m6_node6_gamma3_reconstruction_evidence, docs/m6_node6_transcript_correction_evidence,
# docs/m6_node7_decision_contexts_evidence, docs/m6_node8_exchange_sites_evidence,
# docs/m6_node9_fossil_tracing_evidence, docs/m6_node10_visitedness_evidence,
# docs/m6_node11_target_parity_evidence, docs/m6_target_state_evidence,
# docs/m6_reentry_handoff_evidence, docs/m6_adapted_tracer_evidence, docs/m6_adapted_fold_evidence,
# docs/m6_adapted_schedule_evidence, docs/m6_two_stage_evidence, docs/m6_input_packets_evidence,
# docs/m6_adapter_chains_evidence, docs/m6_packet_iteration_evidence,
# docs/m6_captured_outcomes_evidence, docs/m6_packet_existence_evidence,
# docs/m6_semantic_adequacy_evidence, docs/m6_request_localisation_evidence,
# docs/m6_last_contact_parity_evidence, docs/m6_certified_twin_evidence,
# docs/m6_certificate_uniqueness_evidence, docs/m6_reflection_changes_evidence,
# docs/m6_finite_projection_evidence, docs/m6_lawful_exploration_evidence,
# docs/m6_finite_observations_evidence, docs/m6_c2_criterion_evidence, docs/m6_blank_replay_evidence,
# docs/m6_curve_tracing_evidence, docs/m6_companion_tracing_evidence,
# docs/m6_c2_comparison_evidence, docs/m6_c2_population_evidence, docs/m6_c2_labels_evidence,
# docs/m6_c2_recovery_evidence, docs/m6_return_separation_evidence, docs/m6_permitted_data_bridge_evidence,
# docs/m6_corner_avoidance_evidence, docs/m6_confined_duration_evidence,
# docs/m6_collision_paper_scratch_archive, docs/m6_finite_flux_evidence,
# docs/m6_collision_constraints_evidence, docs/m6_stage3_oc_witness_evidence,
# docs/m6_stage3_residual_components_evidence, docs/m6_stage5_residual_components_evidence,
# docs/m6_stage7_residual_components_evidence, docs/m6_stage9_residual_components_evidence,
# docs/m6_stage11_residual_components_evidence, docs/m6_stage13_residual_components_evidence,
# docs/m6_stage13_zero_forcing_evidence, docs/m6_stage13_reachability_exclusion_evidence,
# docs/m6_nanoda_audit_record_evidence, docs/m2_growth_clock_integration_evidence,
# docs/m2_plateau_reduction_evidence, docs/m2_plateau_separation_audit_evidence,
# docs/m2_plateau_end_strip_evidence, docs/m2_plateau_first_contact_evidence,
# docs/m2_plateau_first_single_pass_evidence) or a path
# beneath one (these 80 reserved names stay refused even where the directory does not exist; the list is closed
# and is not extended), must not lie at any depth beneath any other existing evidence archive, and must not exist
# yet as a file, directory or symlink. An existing directory P strictly between docs/ and the resolved destination
# is an existing evidence archive when (R1) it is the same directory as an existing reserved one, compared by
# file-system identity rather than by spelling (so a spelling that differs only in letter case on a
# case-insensitive volume is caught); (R2) its own name ends in _evidence, ignoring letter case (the naming rule
# docs/<milestone>_evidence of every milestone archive); or (R3) it directly holds an entry named toolchain.txt
# (the first file this script writes into every destination it accepts, so a directory that has once been a
# destination is recognised whatever its name, whether or not its run completed). Archives completed after the
# list was closed are protected by R2 and R3 without any edit of this script. Every check runs before any
# directory is created, anything is built or regenerated, or any evidence is written; a refusal exits 2.
# A path at or beneath docs/F, F being the component of the resolved destination directly beneath docs/, is also
# refused when F differs in spelling from a reserved name docs/N but F and N would name the same entry of docs/ (name
# equivalence in the directory where the name is looked up). A lookup of an entry of docs/ (lstat, no final link
# followed) has three outcomes (L1): found, with its device and inode; absent, the error ENOENT and no other; failed,
# any other error (EIO, EACCES, ...), which is never read as an absent entry. The lookups of docs/F and docs/N decide
# (L2): both found, the same entry exactly when device and inode agree; one found and the other absent, different
# entries; either failed, the file system gave no answer for the pair, and F is refused exactly when it agrees with N
# after canonical decomposition and case folding, the refusal naming the lookup that failed and its error (it does
# not say that the case mode is unknown); both absent, the case mode of docs/ decides, established by read-only
# queries alone (no entry is created):
# (E1) on Darwin, pathconf of the resolved docs/ with _PC_CASE_SENSITIVE (the key os.pathconf_names['PC_CASE_SENSITIVE']
# where the host Python has it, else 11, the value in the SDK's sys/unistd.h): a result > 0 means case-sensitive,
# exactly 0 case-insensitive, and an error, a negative or any other result does not establish the mode (another
# platform makes no such query: 11 means something else there); (E2) otherwise, the documented read-only fallback:
# the first entry of docs/ (sorted) whose name holds an ASCII letter, and no later one, is looked up itself,
# then with those letters in the other case, then itself again; the swapped spelling found as that same entry (the
# same device and inode) means case-insensitive, absent or found as another entry case-sensitive, while a docs/ that
# cannot be listed or holds no such entry, the entry not found at one of its two looks or changed between them, or a
# failed swapped lookup leaves the mode unknown; (E3) case-sensitive: F and N are different names; case-insensitive:
# they are equivalent exactly when they agree after Unicode case folding applied after canonical decomposition;
# unknown: that same comparison decides, so an ambiguous spelling of a reserved name is
# refused, and the refusal says that the case mode of docs/ could not be established. So on a case-insensitive volume
# an equivalent spelling of a reserved name, and every path beneath it, is refused even where the reserved directory
# is absent; on a case-sensitive volume a fresh case-distinct sibling is a different name, protected in its own right
# once a run has written into it (R3; R2 too if its name ends in _evidence in any case); an unrelated fresh destination
# is accepted in every mode, and a failed lookup refuses no spelling that does not agree with a reserved name after
# decomposition and case folding.
#
# Verification: it builds the root library and the Parity sub-root, compiles each
# Parity module, writes the kernel dependency audit and the theorem signatures as evidence, scans the new
# sources for proof placeholders, and runs the existing preserved-milestone check.
# Before the scan it also builds the two roots of the growth-clock modules under TurmiteLean/Highways, compiles
# each of them, and writes their kernel dependency audit (by defining module, private constants included) and
# their signatures as evidence (highways_kernel_axiom_audit.txt, highways_theorem_statements.txt); the scan and
# the audit checks cover them as well.
# It then builds the two roots of the plateau-reduction modules under TurmiteLean/Highways/Plateau, compiles
# each of them, and writes their kernel dependency audit (by defining module, private constants included)
# and their signatures as evidence (plateau_kernel_axiom_audit.txt, plateau_theorem_statements.txt); the scan
# and the audit checks cover them as well.
# Then it builds the root of the plateau end-strip modules under TurmiteLean/Highways/PlateauSeparation,
# compiles each of them, and writes their kernel dependency audit (by defining module, private and generated
# constants included) and their signatures as evidence (plateau_separation_kernel_axiom_audit.txt,
# plateau_separation_theorem_statements.txt); the scan and the audit checks cover them as well.
# Next it builds the root of the plateau first-contact modules under TurmiteLean/Highways/PlateauFirstContact,
# compiles each of them, and writes their kernel dependency audit (by defining module, private and generated
# constants included) and their signatures as evidence (plateau_first_contact_kernel_axiom_audit.txt,
# plateau_first_contact_theorem_statements.txt); the scan and the audit checks cover them as well.
# Last it builds the root of the terminal-sliding modules under TurmiteLean/Highways/PlateauTerminalSliding,
# compiles each of them, and writes their kernel dependency audit (by defining module, private and generated
# constants included) and their signatures as evidence (plateau_terminal_sliding_kernel_axiom_audit.txt,
# plateau_terminal_sliding_theorem_statements.txt); the scan and the audit checks cover them as well.
# The same traversal of that audit writes, to the path that TURMITE_LEAN_KERNEL_IDENTITIES passes to it, the identity
# stream plateau_terminal_sliding_kernel_identities.txt (a new file, distinct from the thirteen historical outputs):
# every audited declaration and every dependency as its Lean.Name components, with the text of each record. The
# stage's audit checks take every name from these identities, never from display text: the stream complete and well
# framed, the declarations distinct, every dependency one of propext, Classical.choice and Quot.sound, the 28 required
# targets present, the transcript byte for byte the records' texts, and each text's status the one that its dependency
# identities determine.
# Before those checks, and before the signatures are written, an independent inventory compares both files with what
# the current environment requires (V7): scripts/plateau_terminal_sliding/KernelReference.lean, a separate Lean
# process that imports the same built modules but neither imports, reads nor runs the audit script (it has its own
# copy of the encoding helpers), enumerates the environment afresh by defining module (private and generated
# constants included; an unproved project declaration stops it), calls collectAxioms for each and derives, in memory,
# in the established order and format, the identity stream and the transcript that this environment requires, its
# count included; only then does it read the two delivered files, by the paths in TURMITE_LEAN_REFERENCE_STREAM and
# TURMITE_LEAN_REFERENCE_TRANSCRIPT, and compare each with its required bytes. A difference, a variable not set or a
# file that cannot be read ends the run with a diagnostic of the first discrepancy (V7); agreement prints one line
# with the live count. It writes nothing. It is independent in its inputs, not in its implementation: it runs on the
# same toolchain and the same built modules as the audit script and calls the same library functions (Name.toString,
# Name.lt and collectAxioms, which for an imported constant returns the list that Lean stored in the built module
# where one is stored).
# Nothing outside turmite-lean is read or written.
set -eu
cd "$(dirname "$0")/.."
ROOT=$(pwd -P)
if [ -z "${EVIDENCE:-}" ]; then
  echo "verify_parity: refused: EVIDENCE is not set or empty; choose a new evidence directory, e.g." >&2
  echo "    EVIDENCE=docs/<milestone>_evidence sh scripts/verify_parity.sh" >&2
  echo "Nothing was built or written." >&2
  exit 2
fi
RESOLVED=$(python3 - "$ROOT" "$EVIDENCE" <<'PY'
import os, sys
root, dest = sys.argv[1], sys.argv[2]
root = os.path.realpath(root)
joined = dest if os.path.isabs(dest) else os.path.join(root, dest)
resolved = os.path.realpath(joined)
docs = os.path.join(root, 'docs')
def refuse(message):
    sys.stderr.write('verify_parity: refused: ' + message + '\nNothing was built or written.\n')
    sys.exit(2)
if resolved == docs or not resolved.startswith(docs + os.sep):
    refuse(f'{dest!r} resolves to {resolved}, outside the authorised docs/ directory of the repository')
historical = ['docs/parity_certificate_evidence', 'docs/one_lap_realisation_evidence',
              'docs/finite_rotor_support_evidence', 'docs/verification_path_check_evidence',
              'docs/return_induction_evidence', 'docs/decision_domain_evidence',
              'docs/anchor_recovery_evidence', 'docs/stored_arcs_evidence',
              'docs/curve_tracing_evidence', 'docs/decision_anchor_evidence',
              'docs/curve_cache_evidence', 'docs/fold_provenance_evidence',
              'docs/parity_input_evidence', 'docs/request_schedule_evidence',
              'docs/reflection_symmetry_evidence', 'docs/axis_exclusion_evidence',
              'docs/axis_zero_evidence', 'docs/anchor_d_tracing_evidence',
              'docs/anchor_d_completion_evidence', 'docs/mirror_orbit_compression_evidence',
              'docs/m6_prefix_reconstruction_evidence', 'docs/m6_node5_companion_tracing_evidence',
              'docs/m6_node6_gamma3_reconstruction_evidence', 'docs/m6_node6_transcript_correction_evidence',
              'docs/m6_node7_decision_contexts_evidence', 'docs/m6_node8_exchange_sites_evidence',
              'docs/m6_node9_fossil_tracing_evidence', 'docs/m6_node10_visitedness_evidence',
              'docs/m6_node11_target_parity_evidence', 'docs/m6_target_state_evidence',
              'docs/m6_reentry_handoff_evidence', 'docs/m6_adapted_tracer_evidence',
              'docs/m6_adapted_fold_evidence', 'docs/m6_adapted_schedule_evidence',
              'docs/m6_two_stage_evidence', 'docs/m6_input_packets_evidence',
              'docs/m6_adapter_chains_evidence', 'docs/m6_packet_iteration_evidence',
              'docs/m6_captured_outcomes_evidence', 'docs/m6_packet_existence_evidence',
              'docs/m6_semantic_adequacy_evidence', 'docs/m6_request_localisation_evidence',
              'docs/m6_last_contact_parity_evidence', 'docs/m6_certified_twin_evidence',
              'docs/m6_certificate_uniqueness_evidence', 'docs/m6_reflection_changes_evidence',
              'docs/m6_finite_projection_evidence', 'docs/m6_lawful_exploration_evidence',
              'docs/m6_finite_observations_evidence', 'docs/m6_c2_criterion_evidence',
              'docs/m6_blank_replay_evidence', 'docs/m6_curve_tracing_evidence',
              'docs/m6_companion_tracing_evidence', 'docs/m6_c2_comparison_evidence',
              'docs/m6_c2_population_evidence', 'docs/m6_c2_labels_evidence',
              'docs/m6_c2_recovery_evidence', 'docs/m6_return_separation_evidence',
              'docs/m6_permitted_data_bridge_evidence', 'docs/m6_corner_avoidance_evidence',
              'docs/m6_confined_duration_evidence', 'docs/m6_collision_paper_scratch_archive',
              'docs/m6_finite_flux_evidence', 'docs/m6_collision_constraints_evidence',
              'docs/m6_stage3_oc_witness_evidence', 'docs/m6_stage3_residual_components_evidence',
              'docs/m6_stage5_residual_components_evidence', 'docs/m6_stage7_residual_components_evidence',
              'docs/m6_stage9_residual_components_evidence', 'docs/m6_stage11_residual_components_evidence',
              'docs/m6_stage13_residual_components_evidence', 'docs/m6_stage13_zero_forcing_evidence',
              'docs/m6_stage13_reachability_exclusion_evidence', 'docs/m6_nanoda_audit_record_evidence',
              'docs/m2_growth_clock_integration_evidence', 'docs/m2_plateau_reduction_evidence',
              'docs/m2_plateau_separation_audit_evidence', 'docs/m2_plateau_end_strip_evidence',
              'docs/m2_plateau_first_contact_evidence', 'docs/m2_plateau_first_single_pass_evidence']
for name in historical:
    archive = os.path.realpath(os.path.join(root, name))
    if resolved == archive or resolved.startswith(archive + os.sep):
        refuse(f'{dest!r} resolves to {resolved}, a historical evidence archive ({name}) or a path beneath it; '
               'these archives are preserved byte-for-byte')
# Nothing is accepted beneath an existing evidence archive. The reserved names above stay refused even where the
# directory does not exist (the list is closed at 80 entries). In addition every existing directory P strictly
# between docs/ and the resolved destination, from the one directly under docs/ downwards, is an archive when
# (R1) it is the same directory as an existing reserved one (file-system identity, not spelling: a letter-case
# alias is caught), (R2) its name ends in _evidence, ignoring case (every milestone archive is
# docs/<milestone>_evidence), or (R3) it directly holds toolchain.txt (the first file written below into every
# accepted destination, so an earlier destination is recognised whatever its name and whether or not its run
# completed). R2 and R3 protect archives completed after the list was closed, with no edit of the list.
reserved = [(name, os.path.join(root, name)) for name in historical if os.path.isdir(os.path.join(root, name))]
parts = os.path.relpath(resolved, docs).split(os.sep)
for depth in range(1, len(parts)):
    parent = os.path.join(docs, *parts[:depth])
    if not os.path.isdir(parent):
        continue
    found = [f'R1 (the same directory as {name})' for name, path in reserved if os.path.samefile(parent, path)]
    if parts[depth - 1].casefold().endswith('_evidence'):
        found.append('R2 (its name ends in _evidence)')
    if os.path.lexists(os.path.join(parent, 'toolchain.txt')):
        found.append('R3 (it holds toolchain.txt)')
    if found:
        refuse(f'{dest!r} resolves to {resolved}, beneath the existing evidence archive '
               f'{os.path.relpath(parent, root)} (recognised by {"; ".join(found)}); '
               'these archives are preserved byte-for-byte')
if os.path.lexists(joined) or os.path.lexists(resolved):
    refuse(f'{dest!r} already exists (file, directory or symlink); choose a genuinely new destination')
# Name equivalence in docs/, the directory where F, the component of the resolved destination directly beneath docs/,
# is looked up: a reserved name docs/N spelled differently from F reserves docs/F and every path beneath it when F and
# N would name the same entry of docs/. (L1) entry() looks docs/X up with lstat (no final link followed) and answers
# ('found', device, inode), ('absent',) for the error ENOENT and no other, or ('failed', errno) for any other error
# (EIO, EACCES, ...): a failed lookup is never read as an absent entry. (L2) For F and N: both found, the same entry
# exactly when device and inode agree; one found and the other absent, different entries; either failed, the file
# system gave no answer for the pair, and F is refused exactly when it agrees with N after canonical decomposition
# and case folding, the refusal naming the lookup that failed and its error (it does not say that the case mode is
# unknown); both absent, the case mode
# of docs/ answers, established once and by read-only queries only: (E1) on Darwin, os.pathconf of the resolved
# docs/ with _PC_CASE_SENSITIVE (os.pathconf_names['PC_CASE_SENSITIVE'] where the host Python has the key, otherwise
# 11, its value in the SDK's sys/unistd.h): > 0 is case-sensitive, exactly 0 case-insensitive; an OSError, a negative
# or any other result establishes nothing (no such query on any other platform, where 11 means something else).
# (E2) The documented read-only fallback: the first entry of docs/ (sorted) whose name holds an ASCII letter, and
# no later one, is looked up (i) itself, (ii) with the case of those letters swapped, (iii) itself again. Unknown when
# docs/ cannot be listed or holds no such entry, when (i) or (iii) is not found or the two differ in device or inode
# (the entry disappeared or changed during the comparison), or when (ii) failed; otherwise (ii) found with the
# entry's own device and inode is case-insensitive, and (ii) absent or found as another entry case-sensitive.
# (E3) Case-sensitive: F and N are different names. Case-insensitive: they are the same entry exactly when they agree
# after canonical decomposition (NFD) followed by Unicode case folding (casefold), a comparison that can only
# over-protect. Unknown: the same comparison protects -- F is refused exactly when it
# agrees with N after NFD and casefold, and the refusal says that the case mode of docs/ could not be established --
# while unrelated fresh destinations stay accepted. Only lookups and queries are made (pathconf, lstat, listdir); no
# probe entry is created.
import errno, unicodedata
first = os.path.relpath(resolved, docs).split(os.sep)[0]
def entry(name):
    try:
        st = os.lstat(os.path.join(docs, name))
    except OSError as error:
        return ('absent',) if error.errno == errno.ENOENT else ('failed', error.errno)
    return ('found', st.st_dev, st.st_ino)
def docs_case_mode():
    if sys.platform == 'darwin':
        try:
            answer = os.pathconf(os.path.realpath(docs), os.pathconf_names.get('PC_CASE_SENSITIVE', 11))
        except (OSError, ValueError, TypeError, AttributeError):
            answer = None
        if type(answer) is int and answer > 0:
            return 'sensitive'
        if type(answer) is int and answer == 0:
            return 'insensitive'
    try:
        listed = sorted(os.listdir(docs))
    except OSError:
        return 'unknown'
    for name in listed:
        probe = ''.join(c.lower() if 'A' <= c <= 'Z' else c.upper() if 'a' <= c <= 'z' else c for c in name)
        if probe != name:
            original, swapped, again = entry(name), entry(probe), entry(name)
            if original[0] != 'found' or again != original or swapped[0] == 'failed':
                return 'unknown'
            return 'insensitive' if swapped == original else 'sensitive'
    return 'unknown'
here, mode = entry(first), None
for name in historical:
    other = name[len('docs/'):]
    if other == first:
        continue
    there = entry(other)
    reason = None
    if here[0] == 'failed' or there[0] == 'failed':
        culprit, code = (first, here[1]) if here[0] == 'failed' else (other, there[1])
        reason = (f'the lookup of docs/{culprit} failed ({errno.errorcode.get(code, code)}), so the file system did '
                  'not say whether the two name the same entry')
        same = (unicodedata.normalize('NFD', first).casefold() == unicodedata.normalize('NFD', other).casefold())
    elif here[0] == 'found' or there[0] == 'found':
        same = here == there
    else:
        mode = docs_case_mode() if mode is None else mode
        if mode == 'unknown':
            reason = 'the case mode of docs/ could not be established'
        same = mode != 'sensitive' and (unicodedata.normalize('NFD', first).casefold()
                                         == unicodedata.normalize('NFD', other).casefold())
    if same and reason:
        refuse(f'{dest!r} resolves to {resolved}, at or beneath docs/{first}, which may name the same entry of docs/ as '
               f'the reserved archive name {name} (name equivalence in docs/: {reason}, and the two spellings agree '
               'after case folding); these archives are preserved byte-for-byte')
    if same:
        refuse(f'{dest!r} resolves to {resolved}, at or beneath docs/{first}, which would name the same entry of docs/ '
               f'as the reserved archive name {name} (name equivalence in docs/); these archives are preserved '
               'byte-for-byte')
print(resolved)
PY
) || exit 2
EVIDENCE="$RESOLVED"
mkdir -p "$EVIDENCE"
{
  lean --version
  lake --version
} > "$EVIDENCE/toolchain.txt"
lake build
lake build TurmiteLean.Parity.All
for module in Symbols Certificate Lap Propagation Transport Decision Walker Itinerary Realisation FiniteSupport LapPreservation Returns History Companions DecisionDomains Observable Anchors StoredArcs Lookups CurvePeriod Tracing TracingQueries SemanticClosure DecisionAnchor TracingE TracingEQueries CurveCache TracingC TracingCQueries ContextFold PathPrefix FoldQueries FoldProvenance ParityInput CompletionFold CompletionProvenance Erasure RequestSchedule VectorInterface Reflection ReflectionLap ReflectionVector AxisEdges AxisCrossings AxisHistory AxisIncidence AxisZero TracingD TracingDQueries CompletionD CompletionFoldD CompletionProvenanceD ErasureD RequestScheduleD VectorInterfaceD MirrorRecognition MirrorPartition MirrorCompression PrefixPresentation PrefixTraversal PrefixReconstruction PrefixOutputs CompanionLookup CompanionTracing CompanionFold CompanionCoverage ReplayTraversal Gamma3Bundle Gamma3Coverage Gamma3Transcript Node7Contexts Node7Parity Node7Schedule Node7Pipeline Node8Exchange Node8Pipeline FossilLookup FossilTracing FossilFold FossilCoverage Node9Pipeline Visited2Lookup Visited2Domain Visited2Table Node10Pipeline Node11Contexts Node11Schedule Node11Pipeline TargetState ReentryAdapters ReentryHandoff AdaptedQueries AdaptedTracing AdaptedCompletion AdaptedFold AdaptedFoldProvenance AdaptedSchedule AdaptedScheduleCorrectness AdaptedInterfaceClosure StageProvenance TwoStage TwoStageAccounting InputPackets InputPacketDeterminism TwoStagePackets AdapterChains ChainDeterminism ChainHistory SecondHandoff PacketIteration IterationAccounting IterationDeterminism IterationSoundness IterationCompletion CapturedIteration CapturedProjections CapturedTransfer PacketExistence CapturedExistence SemanticState SemanticAdequacy SemanticHorizon RequestClosure RequestPersistence RequestLocalisation RequestInstances ContactIndex ContactPersistence ContactParity ContactRequests StageRecord ComponentToggle CertifiedTwin CertificateUniqueness AdmissibleChange ChangeClassification ReflectionLabels SymmetricPair ReflectionReturns VisitedSet FiniteProjection BoundedReturns BoundedLabels Exploration ExplorationInvariants ExplorationCorrectness ExplorationLabels Observation ObservationCorrectness DeterminationEquivalence StageCongruence CandidateCriterion CriterionFinite CriterionObservation BlankReplayState BlankReplayCorrespondence BlankReplayCandidates BlankReplayCoverage BlankReplayObservation SymbolTable TableTrace TableTraceCorrespondence TableLap TablePipeline TableCandidateCurves TableSites TableComponentTrace TableCompanionCollection TableCompanions TableFossils TableCandidateFossils C2Reads C2Core C2Compare C2Correctness C2ReadOrder C2Population C2PopulationFuel C2Coverage C2Labels C2LabelHistory C2LabelCorrespondence C2LabelDetermination C2Selector C2Search C2SearchAccount C2SearchCorrectness C2RecoveryEquivalence IntervalVisits ExtremalCell NonRepetition ReturnSeparation ReturnDataBridge ReturnDataInjectivity ReturnDataRecovery CornerCells CornerVisits BlankReturnCorners CornerAvoidance CarrierCode ConfinedDuration EqualVisitedDuration CornerExcludedDuration VisitFlux VisitFluxSymbols VisitFluxRuns VisitFluxAxis VisitFluxHistory ChangeSymbols ChangeLabelBalance ChangeParityCount CollisionRunConstraints LapTrace BlankEarlyStages Stage3Witness AllLeftLoops Stage3Components Stage3ResidualTarget BlankStage45 Stage5ResidualTarget BlankStage67 Stage7ResidualTarget BlankStage89 Stage9ResidualTarget BlankStage1011 Stage11ResidualTarget BlankStage1213 Stage13ResidualTarget Stage13Lookahead PairChangeConstraints Stage13ZeroForcing ReturnChronology Stage13ReturnWindow Stage13ReachabilityExclusion All; do
  lake env lean "TurmiteLean/Parity/$module.lean"
  echo "Compiled TurmiteLean/Parity/$module.lean"
done
python3 scripts/parity/generate_parity_statement_checks.py
lake env lean scripts/parity/KernelAudit.lean > "$EVIDENCE/kernel_axiom_audit.txt"
lake env lean scripts/parity/TheoremStatements.lean > "$EVIDENCE/theorem_statements.txt"
lake build TurmiteLean.Highways.EdgeClock TurmiteLean.Highways.VisitedBridge
for module in WordWalker FourLeftFourRight GrowthClock AreaClock ZeroTours TourStarts Clock EdgeClock VisitedBridge; do
  lake env lean "TurmiteLean/Highways/$module.lean"
  echo "Compiled TurmiteLean/Highways/$module.lean"
done
python3 scripts/highways/generate_highways_statement_checks.py
lake env lean scripts/highways/KernelAudit.lean > "$EVIDENCE/highways_kernel_axiom_audit.txt"
lake env lean scripts/highways/TheoremStatements.lean > "$EVIDENCE/highways_theorem_statements.txt"
lake build TurmiteLean.Highways.Plateau.Exponential TurmiteLean.Highways.Plateau.Polynomial
for module in Geometry Exponential Polynomial; do
  lake env lean "TurmiteLean/Highways/Plateau/$module.lean"
  echo "Compiled TurmiteLean/Highways/Plateau/$module.lean"
done
python3 scripts/plateau/generate_plateau_statement_checks.py
lake env lean scripts/plateau/KernelAudit.lean > "$EVIDENCE/plateau_kernel_axiom_audit.txt"
lake env lean scripts/plateau/TheoremStatements.lean > "$EVIDENCE/plateau_theorem_statements.txt"
lake build TurmiteLean.Highways.PlateauSeparation.Infinitude
for module in Shadow EndStrip Infinitude; do
  lake env lean "TurmiteLean/Highways/PlateauSeparation/$module.lean"
  echo "Compiled TurmiteLean/Highways/PlateauSeparation/$module.lean"
done
python3 scripts/plateau_separation/generate_plateau_separation_statement_checks.py
lake env lean scripts/plateau_separation/KernelAudit.lean > "$EVIDENCE/plateau_separation_kernel_axiom_audit.txt"
lake env lean scripts/plateau_separation/TheoremStatements.lean > "$EVIDENCE/plateau_separation_theorem_statements.txt"
lake build TurmiteLean.Highways.PlateauFirstContact.Bounds
for module in LocalLaws Contact StoppedShadow Bounds; do
  lake env lean "TurmiteLean/Highways/PlateauFirstContact/$module.lean"
  echo "Compiled TurmiteLean/Highways/PlateauFirstContact/$module.lean"
done
python3 scripts/plateau_first_contact/generate_plateau_first_contact_statement_checks.py
lake env lean scripts/plateau_first_contact/KernelAudit.lean > "$EVIDENCE/plateau_first_contact_kernel_axiom_audit.txt"
lake env lean scripts/plateau_first_contact/TheoremStatements.lean > "$EVIDENCE/plateau_first_contact_theorem_statements.txt"
lake build TurmiteLean.Highways.PlateauTerminalSliding.Terminal
for module in ShiftedData Witnesses Slide Terminal; do
  lake env lean "TurmiteLean/Highways/PlateauTerminalSliding/$module.lean"
  echo "Compiled TurmiteLean/Highways/PlateauTerminalSliding/$module.lean"
done
python3 scripts/plateau_terminal_sliding/generate_plateau_terminal_sliding_statement_checks.py
TURMITE_LEAN_KERNEL_IDENTITIES="$EVIDENCE/plateau_terminal_sliding_kernel_identities.txt" lake env lean scripts/plateau_terminal_sliding/KernelAudit.lean > "$EVIDENCE/plateau_terminal_sliding_kernel_axiom_audit.txt"
TURMITE_LEAN_REFERENCE_STREAM="$EVIDENCE/plateau_terminal_sliding_kernel_identities.txt" TURMITE_LEAN_REFERENCE_TRANSCRIPT="$EVIDENCE/plateau_terminal_sliding_kernel_axiom_audit.txt" lake env lean scripts/plateau_terminal_sliding/KernelReference.lean
lake env lean scripts/plateau_terminal_sliding/TheoremStatements.lean > "$EVIDENCE/plateau_terminal_sliding_theorem_statements.txt"
EVIDENCE="$EVIDENCE" python3 - <<'PY'
from pathlib import Path
import re
sources = [*Path('TurmiteLean/Parity').glob('*.lean'), *Path('scripts/parity').glob('*.lean')]
for path in sources:
    text = path.read_text()
    if path.name != 'KernelAudit.lean':
        assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b', text), path
    else:
        # The audit script names the forbidden tokens in order to reject them.
        assert not re.search(r'\b(sorry|admit|native_decide|unsafe|implemented_by)\b', text), path
import os
audit = Path(os.environ['EVIDENCE'] + '/kernel_axiom_audit.txt').read_text()
lines = audit.splitlines()
assert lines, 'Empty kernel dependency audit'
for line in lines:
    assert re.match(r"^'TurmiteLean\.Parity\.[^ ]+' (does not depend on any axioms|depends on axioms: \[.*\])$", line), line
    if 'depends on axioms:' in line:
        used = set(line.rsplit('[', 1)[1].rstrip(']').split(', '))
        assert used <= {'propext', 'Classical.choice', 'Quot.sound'}, line
highways = [*Path('TurmiteLean/Highways').glob('*.lean'), *Path('scripts/highways').glob('*.lean')]
for path in highways:
    text = path.read_text()
    if path.name != 'KernelAudit.lean':
        assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b', text), path
    else:
        assert not re.search(r'\b(sorry|admit|native_decide|unsafe|implemented_by)\b', text), path
    assert not re.search(r'#eval|#reduce', text), path
haudit = Path(os.environ['EVIDENCE'] + '/highways_kernel_axiom_audit.txt').read_text().splitlines()
assert haudit, 'Empty growth-clock kernel dependency audit'
for line in haudit:
    # names: the Highways namespace, or an auxiliary lemma that Lean created on demand for a library definition
    assert re.match(r"^'(_private\.)?TurmiteLean\.(Highways|Parity)\.[^ ]+' (does not depend on any axioms|depends on axioms: \[.*\])$", line), line
    if 'depends on axioms:' in line:
        used = set(line.rsplit('[', 1)[1].rstrip(']').split(', '))
        assert used <= {'propext', 'Classical.choice', 'Quot.sound'}, line
for name in ('TurmiteLean.Highways.ofParity_step', 'TurmiteLean.Highways.GrowthClock.fast_parity',
             'TurmiteLean.Highways.GrowthClock.footprint_at_offset', 'TurmiteLean.Highways.EdgeClock.return_balance',
             'TurmiteLean.Highways.EdgeClock.local_hit_clock', 'TurmiteLean.Highways.EdgeClock.sharp_zero_clock',
             'TurmiteLean.Highways.EdgeClock.sharp_zero_area', 'TurmiteLean.Highways.EdgeClock.sharp_quarter_area',
             'TurmiteLean.Highways.VisitedBridge.seen_at_return'):
    assert any(line.startswith("'" + name + "' ") for line in haudit), name
plateau = [*Path('TurmiteLean/Highways/Plateau').glob('*.lean'), *Path('scripts/plateau').glob('*.lean')]
for path in plateau:
    text = path.read_text()
    if path.name != 'KernelAudit.lean':
        assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b', text), path
    else:
        assert not re.search(r'\b(sorry|admit|native_decide|unsafe|implemented_by)\b', text), path
    assert not re.search(r'#eval|#reduce', text), path
paudit = Path(os.environ['EVIDENCE'] + '/plateau_kernel_axiom_audit.txt').read_text().splitlines()
assert paudit, 'Empty plateau-reduction kernel dependency audit'
for line in paudit:
    assert re.match(r"^'(_private\.)?TurmiteLean\.Highways\.Plateau\.[^ ]+' (does not depend on any axioms|depends on axioms: \[.*\])$", line), line
    if 'depends on axioms:' in line:
        used = set(line.rsplit('[', 1)[1].rstrip(']').split(', '))
        assert used <= {'propext', 'Classical.choice', 'Quot.sound'}, line
for name in tuple('TurmiteLean.Highways.Plateau.' + n for n in ('firstReturn', 'lastReturn', 'footprint',
        'EqualVisitedBound', 'GapBound', 'ZeroWorkBound', 'TimeAreaBound', 'finish_eq_T_firstReturn',
        'start_eq_T_lastReturn', 'zeroGap_eq', 'footprint_nodup', 'footprint_length', 'mem_footprint',
        'area_of_mem_interval', 'area_eq_iff_mem_interval', 'area_eq_iff_presented', 'plateau_correspondence',
        'firstReturn_le_lastReturn_succ', 'empty_iff_same_tour', 'empty_no_return', 'singleton_return',
        'proper_interval', 'zeroGap_eq_zero_iff', 'presenting_length', 'equal_visited_same_plateau',
        'odd_collision_same_plateau', 'zeroGap_lt', 'Z_zero', 'three_Z_lt', 'first_hits_le',
        'time_lt_area_exp', 'gap_of_equalVisited', 'equalVisited_of_gap', 'zeroWork_of_gap', 'gap_of_zeroWork',
        'timeArea_of_zeroWork', 'zeroWork_of_timeArea', 'equalVisitedBound_iff_gapBound',
        'gapBound_imp_zeroWorkBound', 'zeroWorkBound_imp_gapBound', 'zeroWorkBound_iff_timeAreaBound',
        'polynomial_bounds_equivalent')):
    assert any(line.startswith("'" + name + "' ") for line in paudit), name
separation = [*Path('TurmiteLean/Highways/PlateauSeparation').glob('*.lean'),
              *Path('scripts/plateau_separation').glob('*.lean')]
for path in separation:
    text = path.read_text()
    if path.name != 'KernelAudit.lean':
        assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b', text), path
    else:
        assert not re.search(r'\b(sorry|admit|native_decide|unsafe|implemented_by)\b', text), path
    assert not re.search(r'#eval|#reduce', text), path
saudit = Path(os.environ['EVIDENCE'] + '/plateau_separation_kernel_axiom_audit.txt').read_text().splitlines()
assert saudit, 'Empty plateau end-strip kernel dependency audit'
for line in saudit:
    assert re.match(r"^'(_private\.)?TurmiteLean\.Highways\.PlateauSeparation\.[^ ]+' (does not depend on any axioms|depends on axioms: \[.*\])$", line), line
    if 'depends on axioms:' in line:
        used = set(line.rsplit('[', 1)[1].rstrip(']').split(', '))
        assert used <= {'propext', 'Classical.choice', 'Quot.sound'}, line
for name in tuple('TurmiteLean.Highways.PlateauSeparation.' + n for n in ('labelDifference', 'returnMask',
        'labelDifference_admissible', 'field_eq_toggle', 'returnMask_visitCount_zero',
        'returnMask_visitCount_one_zero', 'returnMask_not_companion', 'returnMask_visitCount_two_zero',
        'returnMask_off_origin_curves', 'field_shadow', 'visitCount_shadow', 'visited_shadow',
        'same_plateau_visited_eq', 'firstReturn_odd', 'lastReturn_even', 'firstReturn_ne_lastReturn',
        'nonempty_proper', 'end_strip_records_ne', 'collision_margin', 'collision_margin_odd',
        'collision_margin_exists', 'equal_visited_mem_plateau', 'end_strip_isolated', 'last_odd_return_mem',
        'last_odd_return_isolated', 'third_last_odd_return_mem', 'third_last_odd_return_isolated', 'H4_lower',
        'H4_unbounded', 'tour_H4_mono', 'tour_H4_unbounded', 'tour_H4_strict_increase', 'late_nonempty_plateau',
        'infinitely_many_isolated_odd_returns')):
    assert any(line.startswith("'" + name + "' ") for line in saudit), name
contact = [*Path('TurmiteLean/Highways/PlateauFirstContact').glob('*.lean'),
           *Path('scripts/plateau_first_contact').glob('*.lean')]
for path in contact:
    text = path.read_text()
    if path.name != 'KernelAudit.lean':
        assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b', text), path
    else:
        assert not re.search(r'\b(sorry|admit|native_decide|unsafe|implemented_by)\b', text), path
    assert not re.search(r'#eval|#reduce', text), path
caudit = Path(os.environ['EVIDENCE'] + '/plateau_first_contact_kernel_axiom_audit.txt').read_text().splitlines()
assert caudit, 'Empty plateau first-contact kernel dependency audit'
for line in caudit:
    assert re.match(r"^'TurmiteLean\.Highways\.PlateauFirstContact\.[^ ]+' (does not depend on any axioms|depends on axioms: \[.*\])$", line), line
    if 'depends on axioms:' in line:
        used = set(line.rsplit('[', 1)[1].rstrip(']').split(', '))
        assert used <= {'propext', 'Classical.choice', 'Quot.sound'}, line
for name in tuple('TurmiteLean.Highways.PlateauFirstContact.' + n for n in ('SinglePass', 'FirstSinglePass',
        'lapSymbols_toggleOn_iff', 'rotorOf_lapSymbols_toggleOn_ne_iff', 'no_double_pass_of_H1',
        'returnMask_nonempty', 'mask_cell_single_pass', 'single_pass_in_interval', 'firstSinglePass_exists',
        'firstSinglePass_unique', 'firstSinglePass_lt', 'firstSinglePass_three_le', 'zero_below',
        'field_shadow_upto', 'visitCount_shadow_upto', 'visited_shadow_upto', 'mask_not_double_at',
        'mask_positive_iff_singlePass', 'rotor_break', 'no_toggle_after', 'label_shadow_upto',
        'labelDifference_shift', 'first_single_pass_shadow', 'labelDifference_zero_on_gamma', 'gap_bound',
        'gap_bound_parity', 'gap_six', 'margin_bound', 'margin_bound_parity', 'margin_five',
        'contact_bounds_exists', 'first_single_pass_contact')):
    assert any(line.startswith("'" + name + "' ") for line in caudit), name
sliding = [*Path('TurmiteLean/Highways/PlateauTerminalSliding').glob('*.lean'),
           *Path('scripts/plateau_terminal_sliding').glob('*.lean')]
for path in sliding:
    text = path.read_text()
    if path.name != 'KernelAudit.lean':
        assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b', text), path
    else:
        assert not re.search(r'\b(sorry|admit|native_decide|unsafe|implemented_by)\b', text), path
    assert not re.search(r'#eval|#reduce', text), path
# The inventory (scripts/plateau_terminal_sliding/KernelAudit.lean) alone decides WHICH constants are audited: every
# constant whose defining module lies under TurmiteLean/Highways/PlateauTerminalSliding, private and generated ones
# included; no test of a name's spelling decides membership. Its one traversal prints the transcript and writes the
# identity stream plateau_terminal_sliding_kernel_identities.txt; both are read here as bytes, and no name is ever read
# out of display text. In the stream a name is k followed by its k components, root first, each /s: and the lower-case
# hex of the UTF-8 bytes of a string or /n: and the decimal of a number; an identity is the decoded tuple of typed
# components. (V1) The stream is well formed and complete: printable ASCII and LF only, LF-terminated, no empty line;
# the header with N >= 1; N records `D i NAME d DEP_1 ... DEP_d TEXT` with i = 0 ... N-1 in order and d + 5 fields;
# every field fully matching its grammar (decimals without leading zeros, lower-case hex of whole bytes that is valid
# UTF-8, exactly k components); the trailer `end N SUM_d SUM_TEXT_BYTES` with the true totals, nothing after it.
# (V2) The declaration identities are pairwise different. (V3) Every dependency is exactly one of the foundation
# identities propext, Classical.choice and Quot.sound, none twice in a record. (V4) Each required target, the identity
# of the string components TurmiteLean, Highways, PlateauTerminalSliding and its short name, is a record's identity.
# (V5) The transcript's bytes are exactly the records' texts in stream order, each followed by one LF (lean prints an
# information message bare and appends an LF to a text that does not end with one, as no text that passes V6 does).
# (V6) Each text begins with a quote and ends with the status that its dependency fields determine.
tstream_path = os.environ['EVIDENCE'] + '/plateau_terminal_sliding_kernel_identities.txt'
assert os.path.isfile(tstream_path), f'V1: the identity stream {tstream_path} was not written'
tstream = Path(tstream_path).read_bytes()
ttranscript = Path(os.environ['EVIDENCE'] + '/plateau_terminal_sliding_kernel_axiom_audit.txt').read_bytes()
def tcount(field, what):
    assert re.fullmatch(r'0|[1-9][0-9]{0,17}', field), f'V1: {what} is not a decimal without leading zeros: {field!r}'
    return int(field)
def ttext(field, what, nonempty=False):
    assert re.fullmatch(r'(?:[0-9a-f]{2})+' if nonempty else r'(?:[0-9a-f]{2})*', field), \
        f'V1: {what} is not lower-case hexadecimal of whole bytes: {field!r}'
    try:
        return bytes.fromhex(field).decode('utf-8')
    except UnicodeDecodeError:
        raise AssertionError(f'V1: {what} is not valid UTF-8: {field!r}')
def tidentity(field, what):
    parts = field.split('/')
    k = tcount(parts[0], f'the component count of {what}')
    assert len(parts) == k + 1, f'V1: {what} does not hold exactly its {k} components: {field!r}'
    identity = []
    for part in parts[1:]:
        if part.startswith('s:'):
            identity.append(('s', ttext(part[2:], f'a string component of {what}')))
        else:
            assert part.startswith('n:') and re.fullmatch(r'0|[1-9][0-9]*', part[2:]), \
                f'V1: {what} holds a component that is neither s:HEX nor n:DECIMAL: {part!r}'
            identity.append(('n', part[2:]))
    return tuple(identity)
assert re.fullmatch(rb'[ -~\n]*', tstream), 'V1: the identity stream holds a byte that is not printable ASCII or LF'
assert tstream.endswith(b'\n'), 'V1: the identity stream does not end with an LF'
tlines = tstream[:-1].decode('ascii').split('\n')
assert all(tlines), 'V1: the identity stream holds an empty line'
theader = re.fullmatch(r'turmite-lean-kernel-identities 1 plateau_terminal_sliding (\S+)', tlines[0])
assert theader, f'V1: not the header of a terminal-sliding identity stream: {tlines[0]!r}'
tn = tcount(theader.group(1), 'the record count of the header')
assert tn >= 1, 'V1: Empty plateau terminal-sliding kernel dependency audit: the stream holds no record'
ttrailer = re.fullmatch(r'end (\S+) (\S+) (\S+)', tlines[-1])
assert len(tlines) >= 2 and ttrailer, f'V1: the last line of the identity stream is not its trailer: {tlines[-1]!r}'
assert len(tlines) == tn + 2, f'V1: the stream holds {len(tlines) - 2} lines between header and trailer, not N = {tn}'
trecords = []
for i, line in enumerate(tlines[1:-1]):
    fields = line.split(' ')
    assert len(fields) >= 5 and fields[0] == 'D', f'V1: not a record line: {line!r}'
    assert tcount(fields[1], 'a record index') == i, f'V1: record {i} carries the index {fields[1]!r}: {line!r}'
    declared = tidentity(fields[2], f'the name of record {i}')
    d = tcount(fields[3], f'the dependency count of record {i}')
    assert len(fields) == d + 5, f'V1: record {i} holds {len(fields)} fields, not d + 5 = {d + 5}: {line!r}'
    used = [tidentity(f, f'dependency {j + 1} of record {i}') for j, f in enumerate(fields[4:4 + d])]
    trecords.append((declared, used, ttext(fields[-1], f'the text of record {i}', nonempty=True)))
assert (tcount(ttrailer.group(1), 'the record count of the trailer') == tn
        and tcount(ttrailer.group(2), 'the dependency total of the trailer') == sum(len(u) for _, u, _ in trecords)
        and tcount(ttrailer.group(3), 'the text total of the trailer')
        == sum(len(t.encode('utf-8')) for _, _, t in trecords)), f'V1: the trailer does not hold the true totals: {tlines[-1]!r}'
tseen = set()
for i, (declared, used, text) in enumerate(trecords):
    assert declared not in tseen, f'V2: the declaration identity of record {i} occurs in an earlier record: {text!r}'
    tseen.add(declared)
tfoundation = {(('s', 'propext'),): 'propext', (('s', 'Classical'), ('s', 'choice')): 'Classical.choice',
               (('s', 'Quot'), ('s', 'sound')): 'Quot.sound'}
for i, (declared, used, text) in enumerate(trecords):
    assert all(u in tfoundation for u in used), \
        f'V3: record {i} depends on an identity outside propext, Classical.choice and Quot.sound: {text!r}'
    assert len(set(used)) == len(used), f'V3: record {i} lists a dependency twice: {text!r}'
for n in ('shifted_data_iff_record', 'shifted_record_iff',
        'shifted_data_iff', 'mask_avoids_K2_iff', 'shifted_data_iff_K2', 'mask_companion_in_piDom',
        'original_mask_avoids_K2', 'contact_cell_on_companion', 'pi_witness', 'avoidance_fails_at_tau_minus_two',
        'exchange_decisions_opposite', 'F1_witness', 'F0_witness', 'shifted_data_ne_at_tau_minus_two',
        'shifted_data_ne_at_tau_minus_one', 'shifted_data_ne_at_tau', 'shifted_data_ne_at_tau_plus_one',
        'four_differences', 'three_record_differences', 'two_step_slide_iff', 'slide_requires_five',
        'returnMask_shift', 'firstSinglePass_shift', 'firstSinglePass_shift_two', 'slide_package',
        'terminal_alternatives', 'terminal_chain_of_first', 'terminal_sliding'):
    assert (('s', 'TurmiteLean'), ('s', 'Highways'), ('s', 'PlateauTerminalSliding'), ('s', n)) in tseen, \
        f'V4: required target missing from the audit: TurmiteLean.Highways.PlateauTerminalSliding.{n}'
trendered = b''.join(text.encode('utf-8') + b'\n' for _, _, text in trecords)
toffset = next((k for k, (x, y) in enumerate(zip(ttranscript, trendered)) if x != y), min(len(ttranscript), len(trendered)))
assert ttranscript == trendered, (f'V5: the transcript is not, byte for byte, the records\' texts each followed by one '
                                  f'LF: {len(ttranscript)} bytes against {len(trendered)}, first difference at byte {toffset}')
for i, (declared, used, text) in enumerate(trecords):
    status = ("' does not depend on any axioms" if not used
              else "' depends on axioms: [" + ', '.join(tfoundation[u] for u in used) + ']')
    assert text.startswith("'") and text.endswith(status) and len(text) >= len(status) + 2, \
        f'V6: the text of record {i} does not end with the status that its dependency fields determine: {text!r}'
print(f'Proof-source scan passed for {len(sliding)} plateau terminal-sliding Lean files.')
print(f'Kernel dependency audit passed for {tn} plateau terminal-sliding declarations.')
print(f'Proof-source scan passed for {len(contact)} plateau first-contact Lean files.')
print(f'Kernel dependency audit passed for {len(caudit)} plateau first-contact declarations.')
print(f'Proof-source scan passed for {len(separation)} plateau end-strip Lean files.')
print(f'Kernel dependency audit passed for {len(saudit)} plateau end-strip declarations.')
print(f'Proof-source scan passed for {len(plateau)} plateau-reduction Lean files.')
print(f'Kernel dependency audit passed for {len(paudit)} plateau-reduction declarations.')
print(f'Proof-source scan passed for {len(highways)} growth-clock Lean files.')
print(f'Kernel dependency audit passed for {len(haudit)} growth-clock declarations.')
print(f'Proof-source scan passed for {len(sources)} Lean files.')
print(f'Kernel dependency audit passed for {len(lines)} parity-certificate declarations.')
print('Only standard Lean foundations occur; no project-specific or proof-placeholder axioms.')
PY
python3 scripts/verify_preserved_milestones.py
lake build
echo "verify_parity: PASS"
