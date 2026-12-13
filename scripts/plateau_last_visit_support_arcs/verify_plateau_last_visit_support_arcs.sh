#!/bin/sh
# The focused driver for the plateau last-visit-support-arcs declarations: the new modules TurmiteLean.Highways.
# PlateauLastVisitSupportArcs.LastVisit and .SupportArcs of the M2 milestone of 2026-12-12 on the last visit to the
# top-right cell and the exclusion of two support arcs. The four public theorems of the two modules are about a pair of
# odd returns u < v with equal blank return data. Three of the four concern the top-right footprint cell c of the pair;
# in these three a lap k is called a last visit when k < u, the lap k visits c and no lap strictly between k and u
# visits c, and nothing else is assumed of k. (A) There is a last visit k for which the history label at the return u of
# the south side of the north neighbour of c is natParity (k + 1). (B) Every last visit k exchanges c. (C) For every
# last visit k, the history label at the return u of every side of c is natParity (k + 1). The fourth has no cell c
# among its hypotheses. (D) If FirstSinglePass u v rho and v = u + rho + 3, then at no cell of the lattice do both entry
# sides of the cell carry the label difference 1. (A is the lemma proposed at lines 124 to 137 of
# docs/m2_p3_north_edge_history_forcing_audit.md; B and C state, in the form the commission of this milestone fixes, two
# deductions made on paper in item (5) of section 3 of that audit; D and an argument for D are stated in section 2 of
# the commission.)
#
# Run it from the repository root:
#   EVIDENCE=<destination> sh scripts/plateau_last_visit_support_arcs/verify_plateau_last_visit_support_arcs.sh
# The destination: EVIDENCE is an ordinary pathname, relative to the working directory or absolute (a last component
# that begins with a hyphen is a name like any other). Before anything is created, before Lean or Lake is started and
# before anything is written, a destination guard decides whether it may be used: a Python program that this script
# passes to `python3 -I -` on standard input (below). A refusal has status 2, nothing on standard output and two lines
# on standard error, `verify_plateau_last_visit_support_arcs: refused (<class>): <reason>` and `Nothing was created, built or
# written.`; the reason names the destination as given and, where it exists, as resolved, and for a failed lookup the
# path and the error. The classes, in the order of the checks (the first check that applies decides):
#   leaf          the pathname holds a control character (U+0000 to U+001F, U+007F), or its last component, trailing
#                 slashes dropped, is empty (EVIDENCE names /), `.` or `..`;
#   parent        the parent (the directory part; the working directory for a bare name), resolved as the file system
#                 resolves it, every link and dot segment included (os.path.realpath with strict=True), does not exist
#                 or is not a directory;
#   exists        the destination, which is the resolved parent, a slash and the last component AS GIVEN (never
#                 resolved), exists already: an entry of any kind (a file, a directory, a link, dangling or not, or a
#                 spelling that the volume folds onto an existing name);
#   marker        a directory on the chain from the resolved parent up to / directly holds an entry toolchain.txt (of
#                 any kind): it is the output of an earlier run (a completed focused run, an evidence folder), and no
#                 run nests in one, however deep the new child, inside docs/ or outside it;
#   archive       a directory on the chain from the resolved parent up to / is the directory of an archive of the
#                 repository's docs/ (<working directory>/docs resolved): one of the 80 reserved names, or an entry
#                 whose name ends in _evidence, ignoring case, at any depth of the tree that physically lies under
#                 docs/ (the discovery below), each looked up with stat (through a link) and compared by device and
#                 inode, wherever that directory lies; or the destination lies beneath docs/ (a directory of the chain
#                 has docs/'s device and inode, never decided by spelling, so a case variant, a link or another name of
#                 docs/ is docs/) and a directory of the chain strictly between docs/ and the destination has a name
#                 that ends in _evidence, ignoring case;
#   reserved      the first component beneath docs/ is one of the 80 reserved archive names (reserved also where it
#                 does not exist; docs/m6_collision_paper_scratch_archive is one) or names the same entry of docs/ as
#                 one: by device and inode where the file system finds both, by canonical decomposition and case
#                 folding where both are absent and docs/ is case-insensitive (the native pathconf query, else the
#                 read-only fallback probe of the reference);
#   unknown-mode  both are absent, the case mode of docs/ is not established, and the two spellings agree after
#                 canonical decomposition and case folding (an unrelated fresh name stays eligible);
#   lookup        a lookup or resolution that one of these decisions needs failed with an error other than ENOENT
#                 (EACCES, EIO, ELOOP, ...): the parent's resolution, the destination, docs, a reserved name, in the
#                 discovery the lstat of an entry or the stat of an _evidence entry at any depth under docs/, a
#                 directory of the chain, a toolchain.txt; or a listing of the discovery failed with any error, ENOENT
#                 included. A failure of docs, of a reserved name or of the discovery refuses every destination, inside
#                 docs/ or outside it. Such an error is never read as "not there", except that, as in the reference, a
#                 failed lookup of the first component or of a reserved name in the name equivalence (its own lstat)
#                 refuses only when the two spellings agree after case folding;
#   internal      the guard itself failed: python3 not on PATH or older than 3.10, an exception or a non-zero exit of
#                 the guard, an answer that is not an absolute path.
# The discovery of the archives of docs/, bounded: after the stat of each of the 80 reserved names, the guard walks the
# directories that physically belong to docs/. It starts at docs/ (resolved), lists each directory it visits once and
# handles the entries in sorted order, taking an lstat of each. An entry whose name ends in _evidence, ignoring case
# (the discovery folds the case of that one name only, never comparing two names), also gets a stat through links: a
# directory found so, the entry itself or the target of a link wherever it lies, is an archive, kept by its device and
# inode with the entry's path from the working directory (docs/...); the first path found for an identity stays (the
# reserved names first, then the walk, breadth first). The walk descends only into entries that are directories by
# lstat, never through a symbolic link, and never twice into a directory whose device and inode it has visited: it
# covers exactly the tree that physically lies under docs/, the inside of archives included (an archive name can occur
# at any depth), and a directory link, wherever it points (an ancestor, itself, another link, a place outside docs/),
# can neither extend it nor make it loop. On a case-sensitive volume two directories whose names differ only in case
# are two entries with two identities, each protected for itself. An entry that vanished between the listing and its
# lstat (ENOENT) is skipped; a dangling _evidence link (ENOENT from its stat) or an _evidence file gives no identity.
# The order of the checks: leaf; parent; the lookup of the parent; exists; the lookups of docs and of the archives of
# docs/ (class lookup); then, walking up the chain from the resolved parent, each directory's own lookup, toolchain.txt,
# the archive identities and, strictly beneath docs/, the _evidence name; then the reserved and unknown-mode checks of
# the first component beneath docs/. Archive recognition follows the accepted verifier, scripts/verify_parity.sh: its
# reserved list `historical` (copied below in its order), its rules R1 to R3 (R1, the identity of an existing archive,
# here for the reserved names and every _evidence entry under docs/, and R3, the toolchain.txt marker, both on the whole
# chain) and its name equivalence in docs/. Unlike it, every lookup that a decision needs is three-valued (found;
# absent for ENOENT only; failed), and a destination outside docs/ stays available unless the leaf, parent, exists,
# marker or archive rules refuse it. Accepted, EVIDENCE becomes the resolved destination (absolute) and the script
# creates it with `mkdir --` WITHOUT -p, so an entry of any kind at that path stops it with status 2 before anything is
# written, also one that appeared after the guard's lookups. Limits: nothing but that exclusive mkdir protects against
# a change of the file system between the guard's lookups and the mkdir; the script creates one directory, never a
# chain, so a destination beneath a reserved name that does not exist is refused as `parent`; the discovery follows
# no link, which is what bounds it, so an archive name that can be reached only through a directory link does not
# physically belong to docs/ and is recognised only by the marker in its target (docs/plain_link/x_evidence, where
# plain_link leads out of docs/; likewise an _evidence link inside the target of an _evidence link: that target is
# protected, with everything beneath it, but not the place the inner link leads to); an unmarked, unreserved archive
# whose name does not end in _evidence is not recognised, as in the reference; an archive name of docs/, at any depth,
# that leads to a directory high up (/, the repository root) refuses every destination beneath that directory, and a
# failed lookup of the discovery anywhere under docs/ (an unlistable directory, say) refuses every destination; a
# directory that a run created but left without toolchain.txt (it stopped before writing it) is an ordinary
# directory. A destination created by a run that later fails stays as it is; a rerun needs a new destination, never a
# child of the old one.
#
# What it does, in this order: (i) refuses (status 2, a message on standard error, nothing created) unless EVIDENCE is
# set and non-empty, the working directory holds lakefile.toml and lean-toolchain, and the destination guard above
# accepts the destination; (ii) creates it; (iii) checks that lean-toolchain reads leanprover/lean4:v4.34.1 and
# writes `lake env lean --version` to toolchain.txt, which must report version 4.34.1; (iv) builds the two new modules
# explicitly with lake; (v) compiles every *.lean file of TurmiteLean/Highways/PlateauLastVisitSupportArcs, in sorted order,
# with `lake env lean`; (vi) scans those module sources and the two Lean driver files of this directory for forbidden
# tokens and for declarations other than theorems (check_outputs.py scan); (vii) runs the kernel audit KernelAudit.lean,
# which writes the identity stream and the declarations table and prints the transcript; (viii) captures the signatures
# of the four public theorems (TheoremStatements.lean); (ix) checks the four outputs (check_outputs.py check, W1 to
# W11; W11 compares the captured signatures with expected_theorem_statements.txt, kept beside the checker); (x) prints
# `verify_plateau_last_visit_support_arcs: PASS`. Any failing step ends the script with a non-zero status before PASS. The
# destination then holds exactly five files: toolchain.txt and the four plateau_last_visit_support_arcs_* files.
#
# What it establishes: with the pinned toolchain the two new modules build and compile; their sources hold no forbidden
# token, no attribute and no declaration other than theorems; every constant whose defining module lies under
# TurmiteLean/Highways/PlateauLastVisitSupportArcs (private and generated auxiliary constants included) is a theorem or a
# definition that depends on no axiom-level declaration other than propext, Classical.choice and Quot.sound; the public
# surface is exactly the four theorems topRight_cell_north_history_eq_natParity_last_pass,
# topRight_cell_last_pass_exchanged, topRight_cell_side_history_eq_natParity_last_pass and
# not_both_entry_sides_support_of_gap_three, in the sense that the module sources declare no public
# theorem other than these four
# (the scan) and every other audited constant is private or carries a generated-auxiliary name <theorem>._proof_<i>_<j>
# (check_outputs.py check, W9, a test of the name's shape); and the captured signatures of the four equal, byte for
# byte, the expected text kept beside the driver in expected_theorem_statements.txt (W11).
# What it does NOT establish: it audits the new declarations only. The inherited stages (the existing modules and their
# audits) are the accepted verifier's, scripts/verify_parity.sh, which this script does not call, source or read. The
# Lean traversal and the checker read the same environment and the same toolchain, so they are not independent of each
# other; an independent check is the separate exporter and nanoda audit. It says nothing about the mathematics beyond
# what the kernel accepted.
#
# It writes nothing in the repository outside the destination except what `lake build` writes under .lake/ (ignored by
# git), and it regenerates no source file.
set -eu

if [ -z "${EVIDENCE:-}" ]; then
  echo "verify_plateau_last_visit_support_arcs: EVIDENCE must name a destination that does not exist yet" >&2
  exit 2
fi
if [ ! -f lakefile.toml ] || [ ! -f lean-toolchain ]; then
  echo "verify_plateau_last_visit_support_arcs: run it from the repository root (lakefile.toml and lean-toolchain are not here)" >&2
  exit 2
fi
# The destination guard (see the header). It runs before anything is created, before Lean or Lake is started and
# before anything is written; whatever goes wrong with the guard itself is a refusal with status 2 (class internal).
destination_guard() {
  python3 -I - "$1" <<'GUARD'
import errno, os, stat, sys, unicodedata

PROGRAM = 'verify_plateau_last_visit_support_arcs'
# The 80 reserved archive names of the accepted verifier scripts/verify_parity.sh: its list `historical`, copied in its
# order. A reserved name stays reserved where the directory does not exist.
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


class Refusal(Exception):
    """A refusal of the destination: the arguments are its class and its reason."""


def refuse(cls, reason):
    raise Refusal(cls, reason)


def error_name(error):
    """The name of an OSError's errno (EIO, EACCES, ELOOP, ...)."""
    code = getattr(error, 'errno', None)
    return errno.errorcode.get(code, str(code)) if code is not None else type(error).__name__


def look(function, path):
    """A three-valued lookup: ('found', result); ('absent', error) for ENOENT and no other error; ('failed', error)."""
    try:
        return ('found', function(path))
    except OSError as error:
        return ('absent' if error.errno == errno.ENOENT else 'failed', error)


def identity(result):
    return (result.st_dev, result.st_ino)


def fold(name):
    """Canonical decomposition followed by Unicode case folding, as the reference compares two spellings."""
    return unicodedata.normalize('NFD', name).casefold()


def decide(given):
    """The resolved destination (absolute), or a Refusal; the checks run in the order of the header."""
    shown = repr(given)
    # leaf: the pathname and its last component (trailing slashes dropped; the last component is never resolved).
    if any(c < ' ' or c == '\x7f' for c in given):
        refuse('leaf', f'EVIDENCE {shown} holds a control character (U+0000 to U+001F or U+007F)')
    head, leaf = os.path.split(given.rstrip('/'))
    if leaf == '':
        refuse('leaf', f'EVIDENCE {shown} names the root directory: its last component is empty')
    if leaf in ('.', '..'):
        refuse('leaf', f'EVIDENCE {shown} ends in {leaf!r}, which names an existing directory, not a new one')
    # parent: resolved as the file system resolves it, every link and dot segment included.
    asked = head or '.'
    try:
        parent = os.path.realpath(asked, strict=True)
    except OSError as error:
        if error.errno in (errno.ENOENT, errno.ENOTDIR):
            refuse('parent', f'the parent of the destination is not an existing directory: {asked!r} '
                             f'(EVIDENCE {shown}; {error_name(error)})')
        refuse('lookup', f'the resolution of the parent {asked!r} of EVIDENCE {shown} failed ({error_name(error)})')
    parent_item = look(os.stat, parent)
    if parent_item[0] != 'found':
        if parent_item[1].errno in (errno.ENOENT, errno.ENOTDIR):
            refuse('parent', f'the parent of the destination is not an existing directory: {asked!r} '
                             f'(EVIDENCE {shown}; resolved {parent!r}; {error_name(parent_item[1])})')
        refuse('lookup', f'the lookup of the resolved parent {parent!r} of EVIDENCE {shown} failed '
                         f'({error_name(parent_item[1])})')
    if not stat.S_ISDIR(parent_item[1].st_mode):
        refuse('parent', f'the parent of the destination is not an existing directory: {asked!r} '
                         f'(EVIDENCE {shown}; it resolves to {parent!r}, which is not a directory)')
    # exists: the resolved parent, a slash and the last component as given; an entry of any kind is refused.
    destination = parent.rstrip('/') + '/' + leaf
    item = look(os.lstat, destination)
    if item[0] == 'found':
        refuse('exists', f'the destination exists already: EVIDENCE {shown} resolves to {destination!r}, an entry of '
                         'some kind (a file, a directory, a link, dangling or not); a rerun needs a new destination')
    if item[0] == 'failed':
        refuse('lookup', f'the lookup of the destination {destination!r} (EVIDENCE {shown}) failed '
                         f'({error_name(item[1])})')
    where = f'EVIDENCE {shown} (resolved {destination!r})'
    # docs: <working directory>/docs, resolved; beneath it is decided by device and inode, never by spelling.
    try:
        root = os.getcwd()
    except OSError as error:
        refuse('lookup', f'the working directory cannot be determined ({error_name(error)}), so it cannot be '
                         f'established whether {where} lies beneath docs/')
    asked_docs = root.rstrip('/') + '/docs'
    docs = docs_identity = None
    try:
        resolved_docs = os.path.realpath(asked_docs, strict=True)
    except OSError as error:
        if error.errno != errno.ENOENT:
            refuse('lookup', f'the lookup of {asked_docs!r} failed ({error_name(error)}), so it cannot be established '
                             f'whether {where} lies beneath docs/')
        resolved_docs = None
    if resolved_docs is not None:
        item = look(os.stat, resolved_docs)
        if item[0] == 'failed':
            refuse('lookup', f'the lookup of docs, {resolved_docs!r}, failed ({error_name(item[1])}), so it cannot be '
                             f'established whether {where} lies beneath docs/')
        if item[0] == 'found' and stat.S_ISDIR(item[1].st_mode):
            docs, docs_identity = resolved_docs, identity(item[1])
    # The archives of docs/ (their identities count anywhere on the chain): the 80 reserved names, and every entry
    # whose name ends in _evidence, ignoring case, at any depth of the tree that physically lies under docs/ (the
    # discovery of the header: breadth first, entries in sorted order, never through a link, never a directory twice);
    # each looked up with stat, that is through a link, and kept by its device and inode when it is a directory. ENOENT
    # (absent, or a dangling link) gives no identity, and an entry that vanished before its lstat is skipped; any other
    # error of a lookup, and any error of a listing, refuses every destination.
    archives = {}
    if docs is not None:
        for name in historical:
            path = docs.rstrip('/') + '/' + name[len('docs/'):]
            item = look(os.stat, path)
            if item[0] == 'failed':
                refuse('lookup', f'the lookup of the reserved archive name {path!r} failed ({error_name(item[1])}), '
                                 f'so it cannot be established whether {where} lies beneath that archive')
            if item[0] == 'found' and stat.S_ISDIR(item[1].st_mode):
                archives.setdefault(identity(item[1]), name)
        queue, visited, position = [('docs', docs)], {docs_identity}, 0
        while position < len(queue):
            label, directory = queue[position]
            position += 1
            try:
                listed = sorted(os.listdir(directory))
            except OSError as error:
                refuse('lookup', f'the listing of {label!r}, {directory!r}, failed ({error_name(error)}), so it cannot '
                                 f'be established whether {where} lies beneath an archive of docs/ whose name ends in '
                                 '_evidence')
            for found_name in listed:
                path = directory.rstrip('/') + '/' + found_name
                found = look(os.lstat, path)
                if found[0] == 'absent':
                    continue
                if found[0] == 'failed':
                    refuse('lookup', f'the lookup (lstat) of {path!r}, an entry of {label!r}, failed '
                                     f'({error_name(found[1])}), so it cannot be established whether {where} lies '
                                     'beneath an archive of docs/')
                if found_name.casefold().endswith('_evidence'):
                    item = look(os.stat, path)
                    if item[0] == 'failed':
                        refuse('lookup', f'the lookup of the archive {path!r} failed ({error_name(item[1])}), so it '
                                         f'cannot be established whether {where} lies beneath that archive')
                    if item[0] == 'found' and stat.S_ISDIR(item[1].st_mode):
                        archives.setdefault(identity(item[1]), label + '/' + found_name)
                if stat.S_ISDIR(found[1].st_mode) and identity(found[1]) not in visited:
                    visited.add(identity(found[1]))
                    queue.append((label + '/' + found_name, path))
    # The chain from the resolved parent up to /, each directory with its own lookup (its device and inode).
    chain = [parent]
    while chain[-1] != '/':
        chain.append(os.path.dirname(chain[-1]))
    items = [parent_item] + [look(os.stat, directory) for directory in chain[1:]]
    at = None
    if docs_identity is not None:
        for index, item in enumerate(items):
            if item[0] == 'found' and identity(item[1]) == docs_identity:
                at = index
                break
    # Walk up: the directory's own lookup, then toolchain.txt (marker), then the archive identities (anywhere on the
    # chain), then, strictly beneath docs/, the _evidence name.
    for index, (directory, item) in enumerate(zip(chain, items)):
        if item[0] != 'found':
            refuse('lookup', f'the lookup of {directory!r}, a directory on the resolved chain of {where}, failed '
                             f'({error_name(item[1])})')
        if not stat.S_ISDIR(item[1].st_mode):
            refuse('lookup', f'{directory!r}, on the resolved chain of {where}, is not a directory')
        marker = directory.rstrip('/') + '/toolchain.txt'
        mark = look(os.lstat, marker)
        if mark[0] == 'found':
            refuse('marker', f'{where} lies beneath {directory!r}, which directly holds toolchain.txt: the output of an '
                             'earlier run (a completed focused run or an evidence folder), in which no run nests')
        if mark[0] == 'failed':
            refuse('lookup', f'the lookup of {marker!r} failed ({error_name(mark[1])}), so it cannot be established '
                             f'whether {directory!r}, on the resolved chain of {where}, is the output of an earlier run')
        archive = archives.get(identity(item[1]))
        if archive is not None:
            refuse('archive', f'{where} lies beneath {directory!r}, the directory of the archive {archive!r} of docs/ '
                              '(the same device and inode, reached through its name in docs/); archives are preserved '
                              'byte for byte')
        if at is not None and index < at:
            if os.path.basename(directory).casefold().endswith('_evidence'):
                refuse('archive', f'{where} lies beneath {directory!r}, an existing directory under docs/ whose name '
                                  'ends in _evidence, ignoring case (an evidence archive); archives are preserved byte '
                                  'for byte')
    if at is None:
        return destination
    # The first component beneath docs/: a reserved name itself, or one that names the same entry of docs/ (the
    # reference's name equivalence, its logic unchanged: the lookups L1, the pair rule L2, the case mode E1 to E3).
    first = leaf if at == 0 else os.path.basename(chain[at - 1])
    spelled = repr('docs/' + first)
    if 'docs/' + first in historical:
        refuse('reserved', f'{where} lies at or beneath {spelled}, a reserved archive name (reserved also where it does '
                           'not exist); archives are preserved byte for byte')

    def entry(name):
        try:
            result = os.lstat(docs.rstrip('/') + '/' + name)
        except OSError as error:
            return ('absent',) if error.errno == errno.ENOENT else ('failed', error.errno)
        return ('found', result.st_dev, result.st_ino)

    def docs_case_mode():
        if sys.platform == 'darwin':
            try:
                answer = os.pathconf(docs, os.pathconf_names.get('PC_CASE_SENSITIVE', 11))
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
        there = entry(other)
        cls = reason = None
        if here[0] == 'failed' or there[0] == 'failed':
            culprit, code = (first, here[1]) if here[0] == 'failed' else (other, there[1])
            cls = 'lookup'
            reason = (f'the lookup of {("docs/" + culprit)!r} failed ({errno.errorcode.get(code, code)}), so the file '
                      'system did not say whether the two name the same entry')
            same = fold(first) == fold(other)
        elif here[0] == 'found' or there[0] == 'found':
            same = here == there
            basis = 'the file system gives the two the same device and inode'
        else:
            mode = docs_case_mode() if mode is None else mode
            if mode == 'unknown':
                cls, reason = 'unknown-mode', 'the case mode of docs/ could not be established'
            basis = 'docs/ is case-insensitive and the two agree after canonical decomposition and case folding'
            same = mode != 'sensitive' and fold(first) == fold(other)
        if same and reason:
            refuse(cls, f'{where} lies at or beneath {spelled}, which may name the same entry of docs/ as the reserved '
                        f'archive name {name} (name equivalence in docs/: {reason}, and the two spellings agree after '
                        'case folding); archives are preserved byte for byte')
        if same:
            refuse('reserved', f'{where} lies at or beneath {spelled}, which would name the same entry of docs/ as the '
                               f'reserved archive name {name} (name equivalence in docs/: {basis}); archives are '
                               'preserved byte for byte')
    return destination


try:
    if len(sys.argv) != 2:
        refuse('internal', f'the guard expects one argument, EVIDENCE, and was given {len(sys.argv) - 1}')
    if sys.version_info < (3, 10):
        refuse('internal', f'python3 {sys.version.split()[0]} is older than 3.10, which the guard needs '
                           f'(os.path.realpath with strict=True); EVIDENCE {sys.argv[1]!r}')
    answer = decide(sys.argv[1])
    if not answer.startswith('/'):
        refuse('internal', f'the guard computed a destination that is not absolute: {answer!r} '
                           f'(EVIDENCE {sys.argv[1]!r})')
except Refusal as refusal:
    cls, reason = refusal.args
    sys.stderr.write(f'{PROGRAM}: refused ({cls}): {reason}\nNothing was created, built or written.\n')
    sys.stderr.flush()
    sys.stdout.buffer.write(b'R')
    sys.stdout.buffer.flush()
    sys.exit(2)
except Exception as error:
    sys.stderr.write(f'{PROGRAM}: refused (internal): the destination guard failed ({error!r}); EVIDENCE '
                     f'{sys.argv[1:]!r}\nNothing was created, built or written.\n')
    sys.stderr.flush()
    sys.stdout.buffer.write(b'R')
    sys.stdout.buffer.flush()
    sys.exit(2)
sys.stdout.buffer.write(b'A' + os.fsencode(answer))
sys.stdout.buffer.flush()
GUARD
}
guard_internal() {
  case $EVIDENCE in
    *[![:print:]]*) given='(not shown: it holds a non-printable character)' ;;
    *) given="'$EVIDENCE'" ;;
  esac
  printf '%s\n' "verify_plateau_last_visit_support_arcs: refused (internal): $1; EVIDENCE $given" \
    'Nothing was created, built or written.' >&2
  exit 2
}
if ! command -v python3 > /dev/null 2>&1; then
  guard_internal 'python3 is not on PATH, so the destination guard cannot run'
fi
guard_status=0
guard_answer=$(destination_guard "$EVIDENCE") || guard_status=$?
case "${guard_status}:${guard_answer}" in
  2:R) exit 2 ;;
  0:A/*) EVIDENCE=${guard_answer#A} ;;
  *) guard_internal "the destination guard gave no decision (python3 -I exited with status ${guard_status} and printed no absolute destination)" ;;
esac
if ! mkdir -- "$EVIDENCE"; then
  echo "verify_plateau_last_visit_support_arcs: the destination exists already or cannot be created (a rerun needs a new destination): $EVIDENCE" >&2
  exit 2
fi

toolchain=$(cat lean-toolchain)
if [ "$toolchain" != "leanprover/lean4:v4.34.1" ]; then
  echo "verify_plateau_last_visit_support_arcs: lean-toolchain does not read leanprover/lean4:v4.34.1: $toolchain" >&2
  exit 1
fi
lake env lean --version > "$EVIDENCE/toolchain.txt"
if ! grep -Eq 'version 4\.34\.1([^0-9]|$)' "$EVIDENCE/toolchain.txt"; then
  echo "verify_plateau_last_visit_support_arcs: $EVIDENCE/toolchain.txt does not report version 4.34.1" >&2
  exit 1
fi

lake build TurmiteLean.Highways.PlateauLastVisitSupportArcs.LastVisit TurmiteLean.Highways.PlateauLastVisitSupportArcs.SupportArcs

set --
for file in TurmiteLean/Highways/PlateauLastVisitSupportArcs/*.lean; do
  if [ ! -f "$file" ]; then
    echo "verify_plateau_last_visit_support_arcs: no module file under TurmiteLean/Highways/PlateauLastVisitSupportArcs" >&2
    exit 1
  fi
  lake env lean "$file"
  echo "Compiled $file"
  set -- "$@" "$file"
done

python3 -I scripts/plateau_last_visit_support_arcs/check_outputs.py scan --module "$@" \
  --driver scripts/plateau_last_visit_support_arcs/KernelAudit.lean scripts/plateau_last_visit_support_arcs/TheoremStatements.lean

TURMITE_LEAN_KERNEL_IDENTITIES="$EVIDENCE/plateau_last_visit_support_arcs_kernel_identities.txt" \
TURMITE_LEAN_KERNEL_DECLARATIONS="$EVIDENCE/plateau_last_visit_support_arcs_kernel_declarations.txt" \
  lake env lean scripts/plateau_last_visit_support_arcs/KernelAudit.lean > "$EVIDENCE/plateau_last_visit_support_arcs_kernel_axiom_audit.txt"
lake env lean scripts/plateau_last_visit_support_arcs/TheoremStatements.lean > "$EVIDENCE/plateau_last_visit_support_arcs_theorem_statements.txt"

python3 -I scripts/plateau_last_visit_support_arcs/check_outputs.py check "$EVIDENCE" TurmiteLean/Highways/PlateauLastVisitSupportArcs
echo "verify_plateau_last_visit_support_arcs: PASS"
