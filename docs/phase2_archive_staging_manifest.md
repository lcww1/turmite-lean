# Phase II archival staging manifest — authorised exact selection

**STAGE 1 PASS.** The single authorised report correction is documented separately. This manifest records the exact pre-staging tree and procedure; commit/tag verification is reported afterward.

## Exact counts and authority

The release contains **871 files**: **106 inherited tracked files**, unchanged, and **765 explicit additions**. All original 725 proposed files remain included. The increase consists solely of the authorised integrity note, original-version provenance and fresh release verification records.

The user authorised both controlled stages, conditional on all verification gates. Historical evidence, including approximately 10.6 MB of duplicated outputs, is deliberately retained. [Release integrity note](phase2_release_integrity_note.md) records the only accepted-document exception. No mathematical source or historical verification inventory/script is changed.

The [machine index](phase2_closure_evidence/archive_payload_manifest.json) resolves all payload digests except its own. Its SHA-256 is measured independently and supplied to the payload checker. Five finalisation controls defer numeric digests here to that index, preventing cyclic hashes; the index itself uses an explicit externally anchored null self-digest. No other digest is omitted.

## Included files

| Repository-relative path | Pre-staging Git status | SHA-256 | Category | Reason / uncertainty |
|---|---|---|---|---|
| `.github/workflows/lean_action_ci.yml` | tracked, unchanged | `ee2346831f3d27d3c532e86b153c306b28d019f5b4cd9f0b863eb0ba57799fc6` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `.gitignore` | tracked, unchanged | `5c9903409bf71b5515edec02238f10dc9a81708e369e96eda08bfec70a92bee1` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `AGENTS.md` | tracked, unchanged | `7e632be6082a26a60499bdb08c1463c2be3dfb64d0305646143b971ba3d74d66` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `README.md` | tracked, unchanged | `b219c2e170d857a7416737a80eb8868d64c96c2d685e2e62c603029c71074e8a` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `TurmiteLean.lean` | tracked, unchanged | `d7073d4c74149898066f5d0c3e4432fabe51c9be078abf6dec8f201a2e09fde8` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `TurmiteLean/AffectedPartition.lean` | tracked, unchanged | `2423817e9dc0646df0bdfc750bf0565147bc901224ca91a6558b4c70c368f99f` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `TurmiteLean/AlternatingGraph.lean` | tracked, unchanged | `6248e579323c6a90ae9f32ddde668b5c5d70b9ff1d2c891c682422ed249b719e` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `TurmiteLean/Basic.lean` | tracked, unchanged | `a88fef4d3efa63c9f9f5c948dd5ba1de3ea09d828ce8388ee83fa3d039e734a4` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `TurmiteLean/BoundingBox.lean` | tracked, unchanged | `e6aac872b7293249341c09e45358f8355bb02934ffed25bda4173fc24e18d955` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `TurmiteLean/BoundingBoxCounterexamples.lean` | tracked, unchanged | `1506666aab9794d6d87803235c4244bffb91e0469c72d39745f20ee6907c7a27` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `TurmiteLean/BoundingBoxExamples.lean` | tracked, unchanged | `f6d152a0f51916fcca60c5044a3487fb3094b156efe5b3a8dd30981bc6435fe7` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `TurmiteLean/BoundingBoxReconstruction.lean` | tracked, unchanged | `e12df0f699f82b46db594d2a93bb6b1f98da06e5ead33725dc684314ab624730` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `TurmiteLean/ComponentCardinality.lean` | tracked, unchanged | `697cf79b9e6490741fe3caa330872365701a0ee38b8223aab87a786dab3a2cbf` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `TurmiteLean/Examples.lean` | tracked, unchanged | `3729004fb80926065b9d3708a10f58b8492c06a4540ba6a986a0c4574dae6dbc` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `TurmiteLean/ExchangedArcGeometry.lean` | tracked, unchanged | `eadbdfa5b0c32a709606ea346f34c105ea00cc3d41cb7a551fc1615826a533f9` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `TurmiteLean/ExchangedCells.lean` | tracked, unchanged | `4b485ba3e78943e99c51bc8d0ab2a6f0fcc37f73afe13fdbcf93472958c20ec6` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `TurmiteLean/FiniteCardinality.lean` | tracked, unchanged | `b3b53d2ce0ebd75800a95a5dba56fed05415003ee3f0595fef8f005681fbbf97` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `TurmiteLean/FiniteCycles.lean` | tracked, unchanged | `dffe78285449f4d7c642337fccfac05d17e7d348c82bb28853054d9ef6016a13` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `TurmiteLean/GeometricExamples.lean` | tracked, unchanged | `2459bd0dcdd38e9c7a0493bd97c1d3b05856175dcde346a1144866c199a912d2` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `TurmiteLean/GeometricSkeleton.lean` | tracked, unchanged | `120582a3c3e2d741de0546075078cbb54ebaa2df60ab4f4eb8c525123daafd4a` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `TurmiteLean/GeometricSupport.lean` | tracked, unchanged | `5bc96929ffb9e46cdc10fec45c82086861130e165eb6de347b09aeca3ca6fd6d` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `TurmiteLean/JoinSplitExamples.lean` | tracked, unchanged | `22665146e519a991e0d6af886959c871efc2acf027ac94640129acd149bd080f` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `TurmiteLean/JoinSplitIdentity.lean` | tracked, unchanged | `0920e924566606cde02705224661a1c89f5c7f7ad81ebcdb97dc488a339afc9a` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `TurmiteLean/Lattice.lean` | tracked, unchanged | `23c4ba2a5c1aad6817b66cba3fe02c484a2ca614142f6e58dace46772ab673a6` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `TurmiteLean/LocalSurgery.lean` | tracked, unchanged | `4603c33d50dfee19e8816ca6f333cb17c437c0bac7c996478d435710f8e7fe88` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `TurmiteLean/Matching.lean` | tracked, unchanged | `7f0ec2da051136e3f2d34b4a8ebda1ac10d9e6912f07ca9d658ba8a77df7fb0b` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `TurmiteLean/OrbitCorrespondence.lean` | tracked, unchanged | `f664362d462859a245e27a2d8b01375dc8f54732f84c5d753b25e4bcbb04eb2f` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `TurmiteLean/Phase2/All.lean` | untracked; authorised addition | `bb5674f58e87ab5bd1882d347e636a92844f35ad89ae3f39b22c79953473fba3` | Lean mathematical source / audit probe | Accepted mathematical source or kernel verification probe; retain exact bytes.  |
| `TurmiteLean/Phase2/CurrentPermutation.lean` | untracked; authorised addition | `8576ed008d22ebb90b6c850a7c8e86184deca082cd5f418d711b46d29682f939` | Lean mathematical source / audit probe | Accepted mathematical source or kernel verification probe; retain exact bytes.  |
| `TurmiteLean/Phase2/EntryPorts.lean` | untracked; authorised addition | `9c95e09f1b52746143833d8a59c40a9c67e8068b8cb416cbfc73a340567ec2d8` | Lean mathematical source / audit probe | Accepted mathematical source or kernel verification probe; retain exact bytes.  |
| `TurmiteLean/Phase2/IntervalBoundingBox.lean` | untracked; authorised addition | `c998c8695766a1d6ad443f1e40ec42bb58da149ce176689bfd8ea1dee34ba29f` | Lean mathematical source / audit probe | Accepted mathematical source or kernel verification probe; retain exact bytes.  |
| `TurmiteLean/Phase2/IntervalBoundingBoxExamples.lean` | untracked; authorised addition | `fc068b77c703e3cda24a28a1e453b4f3c7a384e47c39a3cf5369cc45b16c470c` | Lean mathematical source / audit probe | Accepted mathematical source or kernel verification probe; retain exact bytes.  |
| `TurmiteLean/Phase2/IntervalGeometry.lean` | untracked; authorised addition | `24c8ac410dc30ef2548fffd3edc4692d5b468c26e16ad94841428000cb0b6654` | Lean mathematical source / audit probe | Accepted mathematical source or kernel verification probe; retain exact bytes.  |
| `TurmiteLean/Phase2/IntervalSupportReconstruction.lean` | untracked; authorised addition | `c6893debaa1754f8935e35f58f606e8a42d653e279ef32e51cb99bf1baf717e9` | Lean mathematical source / audit probe | Accepted mathematical source or kernel verification probe; retain exact bytes.  |
| `TurmiteLean/Phase2/LocalSwitch.lean` | untracked; authorised addition | `3f051550883d4b596f7aeed900e7b1077286178f3439c3e23199782d0f2ff8f2` | Lean mathematical source / audit probe | Accepted mathematical source or kernel verification probe; retain exact bytes.  |
| `TurmiteLean/Phase2/LocalSwitchExamples.lean` | untracked; authorised addition | `2bcf8844f942c5251932506e1e9a57036e7630ed9f7c3f2ddb42586a6a2ac84a` | Lean mathematical source / audit probe | Accepted mathematical source or kernel verification probe; retain exact bytes.  |
| `TurmiteLean/Phase2/OrbitReconstruction.lean` | untracked; authorised addition | `b2fb1e93ac6e9eeac3d93dcc02aa9f00c918b7a4d9acec082576583a8a0be822` | Lean mathematical source / audit probe | Accepted mathematical source or kernel verification probe; retain exact bytes.  |
| `TurmiteLean/Phase2/OrbitReconstructionExamples.lean` | untracked; authorised addition | `8a4dc01524a78839e4eb486a83ecf89ad0d9127ecb744db0ca49d3342ccc034b` | Lean mathematical source / audit probe | Accepted mathematical source or kernel verification probe; retain exact bytes.  |
| `TurmiteLean/Phase2/SegmentPermutation.lean` | untracked; authorised addition | `e51d748e26efc21a6b2c7283a63695dc6f598799ef4c0a2d3b8a5fbdf5617256` | Lean mathematical source / audit probe | Accepted mathematical source or kernel verification probe; retain exact bytes.  |
| `TurmiteLean/Phase2/SwitchCompatibility.lean` | untracked; authorised addition | `d8def2303c0d0437389a530367fae7c47ab8d7b76d4cfed91a477d2711fa7f77` | Lean mathematical source / audit probe | Accepted mathematical source or kernel verification probe; retain exact bytes.  |
| `TurmiteLean/Phase2/SwitchFactorisation.lean` | untracked; authorised addition | `1b567ca09c2bd418c52aa44ed6114cfa586c6ce1d5a5ec14136c27d48f472331` | Lean mathematical source / audit probe | Accepted mathematical source or kernel verification probe; retain exact bytes.  |
| `TurmiteLean/ReconstructionBijection.lean` | tracked, unchanged | `196f35e045207d9f559fad9c97c8cf91a3f26bfdf68a5b68ca19d3d23ce14e3f` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `TurmiteLean/ReconstructionConnectivity.lean` | tracked, unchanged | `167242a9d24f9f4516efde1424f45bacec2c952c41fc6681744211c36fc356fa` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `TurmiteLean/ReconstructionExamples.lean` | tracked, unchanged | `58590b2a5f6de6b1e1bee279248e612d80704db9d615651fbdd4a51c96daa091` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `TurmiteLean/SegmentExtraction.lean` | tracked, unchanged | `09827b60fbe0332d22c67958cc139e6ed9bd20835a4a54518cb57543de1d5c06` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `TurmiteLean/SegmentGeometry.lean` | tracked, unchanged | `4a2d0bd71c79ac3669765f361bf0df9085f2a001c225bcf2b63923914e8cd72a` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `TurmiteLean/SequentialRepairing.lean` | tracked, unchanged | `0605ce1418a01ee75dd1c0c6a79b3550b1823a5b26399479b4972684151f9fb1` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `TurmiteLean/SurgeryComputation.lean` | tracked, unchanged | `d72833ed94dfc6ba648c8140d8cf63bde158dfb6e1be4875fc1277888a178848` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `TurmiteLean/TilingConnectivity.lean` | tracked, unchanged | `67c231424d0833ec99c3941a1a80b148827ff0c5644ab5f8e7df2f17244b0b28` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `TurmiteLean/TruchetOrientation.lean` | tracked, unchanged | `a5f839bbfddbfeae650765cf405a0d353cfc71cc2b136efbaad2c3e8e614bcd8` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `TurmiteLean/TruchetTiles.lean` | tracked, unchanged | `f298b1a5d11f2c2c0bc8b798efef163271a8a8fafee064b900351beeffbe12da` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `TurmiteLean/UnaffectedComponents.lean` | tracked, unchanged | `25a98a24afce38272822dbeedf06981a47545a70a0fc98208242664e57aa18fb` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/archive_evidence/build.txt` | tracked, unchanged | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/archive_evidence/command_runs.json` | tracked, unchanged | `4ab1888d3008405ee957d8f611dbb64501787b4d2210d6927856c8c0149360f7` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/archive_evidence/final_review.json` | tracked, unchanged | `630ae5dcbfd8567af1f4430f079825bc4a844ef56a1bf804ac5d4444b627283c` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/archive_evidence/inclusion_paths.txt` | tracked, unchanged | `3142db96f2d687037536d85438ee723dc95b115014df9803448eb0a76559ee07` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/archive_evidence/inspection.json` | tracked, unchanged | `e733e5dabcfd5da1595aa0b2d3acc440cd949dc9a02d2b5503bfcaa7303b41b5` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/archive_evidence/integrity_check.json` | tracked, unchanged | `61a3c9011d4c36bdddafb874fff8c10639a9a6fd6491b8d8f25bbd643bfea0e1` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/archive_evidence/proposed_commit_message.txt` | tracked, unchanged | `8e9eb5c16899c448b17159170103d2db00830d9d302c86fdc1f057363c75ae05` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/archive_evidence/proposed_tag_message.txt` | tracked, unchanged | `0d8e001f9a8deb6d676e744e9021bef904a5fa97cb04e16fe76b71921a2519a9` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/archive_evidence/reproduction_build.txt` | tracked, unchanged | `ead50d48792bc8a6119972bb72058025c8510930cc76d3a0752b5911994cb9bf` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/archive_evidence/reproduction_verify.txt` | tracked, unchanged | `f342f6fe94f07fccecd11d8b559580f72a14091918f404fd3daeff590f6681df` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/archive_evidence/verify.txt` | tracked, unchanged | `f342f6fe94f07fccecd11d8b559580f72a14091918f404fd3daeff590f6681df` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/archive_preparation_report.md` | tracked, unchanged | `43f803ed3d88cad3b3f487fa5044e2e03380648946c1050258eb34c22d5adc5a` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/archive_staging_manifest.md` | tracked, unchanged | `63f1fd25929b45b2792fff8bdc0695679b86cfe02b560d290458935e1f1163af` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/closure_evidence/baseline_manifest.json` | tracked, unchanged | `8b3e9c1c9c003fc44189fc00d8b6cacff48b115d8f933196632930a5ecefbe65` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/closure_evidence/baseline_state.json` | tracked, unchanged | `cf05aeb7b3fd77d01cbf4b69ea0ece665c647f6b018d5fc73feec11a5dbd5dd8` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/closure_evidence/c2_comparison.json` | tracked, unchanged | `b7312c869f360493133b7defc7c5c751af222d740b595f8952da9c22f69ecc2b` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/closure_evidence/c2_kernel_axiom_audit.txt` | tracked, unchanged | `efd742fc8d5eb637230020b10c97e7aaf91aa778d683381bd99aeb418eba68d5` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/closure_evidence/c2_statement_checks.lean.txt` | tracked, unchanged | `558fcb037150ee35a9bebfb34c642dad3526894858684d2e83168a508d1c5656` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/closure_evidence/c2_theorem_statements.txt` | tracked, unchanged | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/closure_evidence/c2_verification_log.txt` | tracked, unchanged | `f342f6fe94f07fccecd11d8b559580f72a14091918f404fd3daeff590f6681df` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/closure_evidence/catalogue_declarations.json` | tracked, unchanged | `0d82ca8240b9f05cb179dd5c846638e1cac611fa509ffd90150cc800e1265416` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/closure_evidence/change_audit.json` | tracked, unchanged | `f75858b13cd1399c2a3d436223bdc46afce1dc8025c2fc89468410b64474f0b5` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/closure_evidence/citation_check.json` | tracked, unchanged | `872f8b974d053ca097ad05a7f1b70376a6155b9c3c8f643aa0202810b1e26d32` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/closure_evidence/command_runs.json` | tracked, unchanged | `8ee35bed6f47d16c4c4df7735a33d67c677fa86f18df0c497487b18cff57ef46` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/closure_evidence/correspondence_declarations.json` | tracked, unchanged | `2c02aff84c3bc3ba4394ab6af5e192b6fbf8806e026eaf4f2c7150f5cde5c5fc` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/closure_evidence/declaration_index.json` | tracked, unchanged | `a4f68c8cb6c192379956adb714be4a05e3c0c01b8d83fda01557dde902587823` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/closure_evidence/final_build.txt` | tracked, unchanged | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/closure_evidence/final_c2_comparison.json` | tracked, unchanged | `064390e61803c29689d0484a542d3d103caf3523dd0c625666da45f328f56eb2` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/closure_evidence/final_state.json` | tracked, unchanged | `5345ca74cb9218fd27975098391ace44dd7f253540c4a31c6c0985d52b2dca13` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/closure_evidence/final_verify.txt` | tracked, unchanged | `f342f6fe94f07fccecd11d8b559580f72a14091918f404fd3daeff590f6681df` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/closure_evidence/final_working_tree_manifest.json` | tracked, unchanged | `ff81f6bced8caad71507b9c4ac38757e0e255ebbe89d5542026763a2e6ba6330` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/closure_evidence/initial_build.txt` | tracked, unchanged | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/closure_evidence/initial_verify.txt` | tracked, unchanged | `f342f6fe94f07fccecd11d8b559580f72a14091918f404fd3daeff590f6681df` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/closure_evidence/issues_declarations.json` | tracked, unchanged | `ea398f8bbcec487c720fe2659a2d090b68fd93eda8d3a4f013c019cbb91f275c` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/closure_evidence/manuscript_citations.json` | tracked, unchanged | `036a274b0aa83b037849015ff270713725117813629dd48f6874c3f8a851251e` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/closure_evidence/reference_manifest.json` | tracked, unchanged | `90616388376aa257271d5c66392ac6cd21526de5706e999b81395f8d7c8447a2` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/closure_evidence/report_declarations.json` | tracked, unchanged | `bd6ab6fc1e84e043270f89299a231cdce2fdd30b5b221a086c1dbbabd82d033a` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/closure_verification_log.md` | tracked, unchanged | `db64ef41ce61032deead7f69ee2c204280702fd2f8e1ae9e59fc4f89125c5d2a` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/formal_theorem_catalogue.md` | tracked, unchanged | `85c950cf6f3ad3c2202dd31ff075247bf262f3bbcde4ec7a42e21acb2000ec13` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/initial_programme_closure_report.md` | tracked, unchanged | `255d546db3e4dc011136c0cdd1a5f445ea99c0fabda55201f0e0a061fe752bdd` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/kernel_axiom_audit.txt` | tracked, unchanged | `efd742fc8d5eb637230020b10c97e7aaf91aa778d683381bd99aeb418eba68d5` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/manuscript_lean_correspondence.md` | tracked, unchanged | `53d06d70d20f25708046de20e080bb9a1016d05b0c362212a66c609c9fd1c47b` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/mathematical_specification.md` | tracked, unchanged | `a6b76527fe0c921b2f5a3a847e454ea3125f54b277c729fb166ddf767c63e70b` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/milestone_A_report.md` | tracked, unchanged | `d0abb8b74697f213003bcfa8672f40d7271d8f8af678f79983c2788b2e58fab1` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/milestone_B1_report.md` | tracked, unchanged | `932f0891d4c09ccd289517d25d2b09acdaf70045fc9236d00dc88376143506cc` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/milestone_B1_specification.md` | tracked, unchanged | `a0685eada73b6849f7694813b99fb4f351ad201269175ba61e7a6e75830a607d` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/milestone_B2_report.md` | tracked, unchanged | `844e596ee7b47af8c2c53cd04b9254af78ae0e35d3dddb08a766d1e1cd7dda12` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/milestone_B2_specification.md` | tracked, unchanged | `2f5cb61a77ac0774866c5062942a6612a6b986d792edcf6df794e5a6c5be6f60` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/milestone_C1_geometry_review.md` | tracked, unchanged | `32d4241cfa755ee9c64beefcef5c5f6a2e3d3175c4d27d608424a020a62094a8` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/milestone_C1_report.md` | tracked, unchanged | `955a9107fff516293d342c8640a6e0e643ce7a51c68b4f019fff859664f2ad7b` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/milestone_C1_specification.md` | tracked, unchanged | `f16d5c7593d34ff19d959dbc579af7d255e87d184e63f4a57cac932a6e771f82` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/milestone_C2_baseline_kernel_audit.txt` | tracked, unchanged | `13086cc36204bad3ef81b8fdcd95fc41cc58c5378f9cb022ab02f4a63ab30ab6` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/milestone_C2_baseline_theorem_statements.txt` | tracked, unchanged | `3526d7c7d01f4a617c1ad9b03667bf3f185b24e6ee7f1e2f73a6cbeac5221c1f` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/milestone_C2_baseline_verification.txt` | tracked, unchanged | `7ae0aa5ddf673206efee660278de7d7d9ad53985eafdffa85e4b190567a2eead` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/milestone_C2_report.md` | tracked, unchanged | `81d2ddbb7229a70e49a25b8d32be4d11191273bc21080abe020817bbefb66fdb` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/milestone_C2_specification.md` | tracked, unchanged | `cc4c1662a3766242e74df22765ff62b56a84d16699eecdf0897f7e3b1343820e` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/phase2_D0_implementation_plan.md` | untracked; authorised addition | `e193ddc9af9bc314e46528d9884acd8fb9d8976915d0272d07f4e7fbe8184cf4` | specification / report / release documentation | Accepted milestone specification/report or required closure/release document; retain.  |
| `docs/phase2_D0_mathematical_specification.md` | untracked; authorised addition | `9a9d4e451a5837b76a3041a4bc603062bac8893a73c8cb96bb4c996104332425` | specification / report / release documentation | Accepted milestone specification/report or required closure/release document; retain.  |
| `docs/phase2_D1_evidence/archive_kernel_audit_in_phase2.txt` | untracked; authorised addition | `efd742fc8d5eb637230020b10c97e7aaf91aa778d683381bd99aeb418eba68d5` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D1_evidence/archive_theorem_statements_in_phase2.txt` | untracked; authorised addition | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D1_evidence/archived_build.txt` | untracked; authorised addition | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D1_evidence/archived_verify.txt` | untracked; authorised addition | `f342f6fe94f07fccecd11d8b559580f72a14091918f404fd3daeff590f6681df` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D1_evidence/auditor_self_check.txt` | untracked; authorised addition | `f89c3040299908001ed0c4720f1eb28ea7a6d60e9910b6348f9aff58a0f9f888` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D1_evidence/combined_kernel_axiom_audit.txt` | untracked; authorised addition | `333dfa41a90b17f69974560a93eb97407171fe397e1b82f9f244967e19edf25f` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D1_evidence/compile_All.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D1_evidence/compile_EntryPorts.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D1_evidence/compile_SegmentPermutation.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D1_evidence/final_integrity_check.json` | untracked; authorised addition | `89ae8adbad103ccbeefed12434b97ce00b194378b02f5005f3a900ae205cf972` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D1_evidence/phase2_all_constant_statements.txt` | untracked; authorised addition | `37c804644f9aa6922a7186d665a1d8ad8d1ddae6a691f3ae0ed4938e9c184e3a` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D1_evidence/phase2_build.txt` | untracked; authorised addition | `947fc11e3753c6dd7ebdcf4a124b121d819c589a07c80f1dc99505b3052ed92c` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D1_evidence/phase2_declarations.json` | untracked; authorised addition | `b58073d7396a78c7ccf2e70c91e44a5d0fd715e269507638a72784af45903516` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D1_evidence/phase2_kernel_axiom_audit.txt` | untracked; authorised addition | `6b15abf3d871e9c07bf1ad24e3f553b8f60f1f7de778f6d806c6dd72d127960c` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D1_evidence/phase2_theorem_statements.txt` | untracked; authorised addition | `3c04b35fc74442176890fbbf2ee4888d8a8383fb18c305dc164c20b60a3bac00` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D1_evidence/preservation_manifest.json` | untracked; authorised addition | `df1ea007ef99f67367d9e0a6a6035928b2033179f69e6475d476dddb350009f9` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D1_evidence/toolchain_lake.txt` | untracked; authorised addition | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D1_evidence/toolchain_lean.txt` | untracked; authorised addition | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D1_evidence/verification_summary.json` | untracked; authorised addition | `093c2654f3e7e12e74dc2a1527e650b711ee6e4ecbd98e0a0a74bcdbb67f86de` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D1_evidence/verified_source_sha256.json` | untracked; authorised addition | `b211eb36ceab61d91c33b3e8c6ebdf2b508e473caf5966fc28aaa4bfc5bcc301` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D1_report.md` | untracked; authorised addition | `1338fb764ac4e92b50998c04867c89c624667d87a921330411f8acfd8d576d32` | specification / report / release documentation | Accepted milestone specification/report or required closure/release document; retain.  |
| `docs/phase2_D2_evidence/archive_kernel_audit_in_phase2.txt` | untracked; authorised addition | `efd742fc8d5eb637230020b10c97e7aaf91aa778d683381bd99aeb418eba68d5` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D2_evidence/archive_theorem_statements_in_phase2.txt` | untracked; authorised addition | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D2_evidence/archived_build.txt` | untracked; authorised addition | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D2_evidence/archived_verify.txt` | untracked; authorised addition | `f342f6fe94f07fccecd11d8b559580f72a14091918f404fd3daeff590f6681df` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D2_evidence/baseline_preservation_results.json` | untracked; authorised addition | `a64686b1b12dfa9d2be7992f8d6a6ca3c024f16c4560ec1184d531fbb317029b` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D2_evidence/combined_kernel_axiom_audit.txt` | untracked; authorised addition | `e131f4a105578c733c0c578eb7d4df9467d1f05fa59f89136514e9653f25e7e1` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D2_evidence/compile_All.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D2_evidence/compile_EntryPorts.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D2_evidence/compile_OrbitReconstruction.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D2_evidence/compile_OrbitReconstructionExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D2_evidence/compile_SegmentPermutation.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D2_evidence/d2_all_constant_statements.txt` | untracked; authorised addition | `5ea7ef800751ec07893613ce814f22857651769053e7dd622059e2f8e4c2ffc7` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D2_evidence/d2_declaration_statements.txt` | untracked; authorised addition | `f6710585078269f8268ebc36ced17c9d2b622fe0d92c027064a3966fde628bbb` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D2_evidence/d2_declarations.json` | untracked; authorised addition | `4ba5c11acf519f39dfbc620785c4ac141503656bec5f6b0c55cc40659aaabf49` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D2_evidence/d2_kernel_axiom_audit.txt` | untracked; authorised addition | `f23a5947e31436f81ae73bbc9ddc2093187bd0d2ce4c23e519162f1868824f00` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D2_evidence/d2_theorem_statements.txt` | untracked; authorised addition | `301aac0456790abb9aad9d5ec9aa07a1630c76054d927342ad7e5a6c1f3e8949` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D2_evidence/final_git_status.txt` | untracked; authorised addition | `7c6d57899d5c30e60c5bc964c6e99f2caed62debb2befbc131971bf98c24d380` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D2_evidence/final_integrity_check.json` | untracked; authorised addition | `d26b2c6b1a4e04d304dedcad27f8d6050c211e1d0adff8ef9f251fbb81457b61` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D2_evidence/initial/archive_kernel_audit_in_phase2.txt` | untracked; authorised addition | `efd742fc8d5eb637230020b10c97e7aaf91aa778d683381bd99aeb418eba68d5` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D2_evidence/initial/archive_theorem_statements_in_phase2.txt` | untracked; authorised addition | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D2_evidence/initial/archived_build.txt` | untracked; authorised addition | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D2_evidence/initial/archived_verify.txt` | untracked; authorised addition | `f342f6fe94f07fccecd11d8b559580f72a14091918f404fd3daeff590f6681df` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D2_evidence/initial/combined_kernel_axiom_audit.txt` | untracked; authorised addition | `333dfa41a90b17f69974560a93eb97407171fe397e1b82f9f244967e19edf25f` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D2_evidence/initial/compile_All.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D2_evidence/initial/compile_EntryPorts.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D2_evidence/initial/compile_SegmentPermutation.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D2_evidence/initial/initial_verification_run.txt` | untracked; authorised addition | `6022af17adb075c7f2f114f171297a4b2fd510e3550dcc07067b2de112e02a2b` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D2_evidence/initial/phase2_all_constant_statements.txt` | untracked; authorised addition | `37c804644f9aa6922a7186d665a1d8ad8d1ddae6a691f3ae0ed4938e9c184e3a` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D2_evidence/initial/phase2_build.txt` | untracked; authorised addition | `947fc11e3753c6dd7ebdcf4a124b121d819c589a07c80f1dc99505b3052ed92c` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D2_evidence/initial/phase2_declarations.json` | untracked; authorised addition | `b58073d7396a78c7ccf2e70c91e44a5d0fd715e269507638a72784af45903516` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D2_evidence/initial/phase2_kernel_axiom_audit.txt` | untracked; authorised addition | `6b15abf3d871e9c07bf1ad24e3f553b8f60f1f7de778f6d806c6dd72d127960c` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D2_evidence/initial/phase2_theorem_statements.txt` | untracked; authorised addition | `3c04b35fc74442176890fbbf2ee4888d8a8383fb18c305dc164c20b60a3bac00` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D2_evidence/initial/toolchain_lake.txt` | untracked; authorised addition | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D2_evidence/initial/toolchain_lean.txt` | untracked; authorised addition | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D2_evidence/initial/verification_summary.json` | untracked; authorised addition | `c5b657bc4871e3467aa1ccb0526703869ee44c06cecf1856175e5f08196c96ab` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D2_evidence/initial/verified_source_sha256.json` | untracked; authorised addition | `8cb8a7813ffdf1467dd1aac95120fa90f1c7cc8cedd6f9506a2de2f5e0439ba6` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D2_evidence/initial_integrity_check.json` | untracked; authorised addition | `06a19874137de86b1313242783b04d59a420df65dcd6fb0183f3b16132cffbe4` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D2_evidence/phase2_all_constant_statements.txt` | untracked; authorised addition | `514e35a9792a53c4ca3206418d81fdab4ef37152cf6c76ec2a0470356e0147b5` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D2_evidence/phase2_build.txt` | untracked; authorised addition | `70b2b456e315e07d4d6f9fe6434cc13e2ec65a2ff0d8d43b4fd504e7e6720556` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D2_evidence/phase2_declarations.json` | untracked; authorised addition | `cb73c93402a23003ce29b2e6eb3fa24afdf908e920f7c879db1efda0b0c71744` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D2_evidence/phase2_kernel_axiom_audit.txt` | untracked; authorised addition | `38178f8f2c2bc858369e2d853a8e386f91055feed7dde2a94d8b115ceeef4d76` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D2_evidence/phase2_theorem_statements.txt` | untracked; authorised addition | `8eb5028611a2a1503802ac71f1555124387d53ec503a6d285d9a2bdbbb365b0b` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D2_evidence/preservation_manifest.json` | untracked; authorised addition | `8f24cac64294955e4e323603105d2e9c19c758fbf25dedd3f8f8f756382116ab` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D2_evidence/toolchain_lake.txt` | untracked; authorised addition | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D2_evidence/toolchain_lean.txt` | untracked; authorised addition | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D2_evidence/verification_run.txt` | untracked; authorised addition | `18da1054cb3698a9e563680b62929c84ac0449066487b36acf7618ec26cffb47` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D2_evidence/verification_summary.json` | untracked; authorised addition | `9112985172e6e2f0df0d343f7127739427b3f4678343980bd22abd3f1d6b7d7f` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D2_evidence/verified_source_sha256.json` | untracked; authorised addition | `0baddd5c5e5bd9826c06f775a70e8e9c7ef214a9574e567ff69103b818f3486b` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D2_report.md` | untracked; authorised addition | `8ddf08bb8ace8680db993c5345c695f07bc9feb6ccd6bd02dce68f0e031890e7` | specification / report / release documentation | Accepted milestone specification/report or required closure/release document; retain.  |
| `docs/phase2_D3_evidence/archive_kernel_audit_in_phase2.txt` | untracked; authorised addition | `efd742fc8d5eb637230020b10c97e7aaf91aa778d683381bd99aeb418eba68d5` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_evidence/archive_theorem_statements_in_phase2.txt` | untracked; authorised addition | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_evidence/archived_build.txt` | untracked; authorised addition | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_evidence/archived_verify.txt` | untracked; authorised addition | `f342f6fe94f07fccecd11d8b559580f72a14091918f404fd3daeff590f6681df` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_evidence/baseline_preservation_results.json` | untracked; authorised addition | `c0adf8e837bebe4a967e40a057e3ce3c793c84a6a6596c838a9a9cabe89726c3` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_evidence/combined_kernel_axiom_audit.txt` | untracked; authorised addition | `a1b7c6d7bb845c0fbe631c4337d6e11c87f56bb265131fe8a4ee8302840af04f` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_evidence/compile_All.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_evidence/compile_EntryPorts.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_evidence/compile_IntervalBoundingBox.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_evidence/compile_IntervalBoundingBoxExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_evidence/compile_IntervalGeometry.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_evidence/compile_IntervalSupportReconstruction.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_evidence/compile_OrbitReconstruction.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_evidence/compile_OrbitReconstructionExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_evidence/compile_SegmentPermutation.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_evidence/d3_all_constant_statements.txt` | untracked; authorised addition | `52dde0fb3087c7df60f40ea02183580c6e8db33d915850bf527c20010fecc7ed` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_evidence/d3_declaration_statements.txt` | untracked; authorised addition | `6bc56667768ab93b4bec204ba792e9130abc78fe21c8a55674e6039ade417098` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_evidence/d3_declarations.json` | untracked; authorised addition | `10f4aa5eaae28aea3be1257d94eb56a7dbd5c956d135142e0739da7756311caf` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_evidence/d3_kernel_axiom_audit.txt` | untracked; authorised addition | `7b1730bc9552fcba346b0a8eff7c2f0fcabcf195b4af87d6fb9c407e3095bcbc` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_evidence/d3_theorem_statements.txt` | untracked; authorised addition | `fb7db2b87a9b0b34ac06dabdd2b056595f4f1d9f99b63dab7719e36870ac3399` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_evidence/final_git_status.txt` | untracked; authorised addition | `f91ed826661b47664b92c2626a2d420f7207199222a00d38919a665f09fd3a8b` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_evidence/final_integrity_check.json` | untracked; authorised addition | `e8c9a70a419f71c7b3f54581129dec6c55fedf720c3ceb0b7f92e9ba9d36473d` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_evidence/initial/archive_kernel_audit_in_phase2.txt` | untracked; authorised addition | `efd742fc8d5eb637230020b10c97e7aaf91aa778d683381bd99aeb418eba68d5` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_evidence/initial/archive_theorem_statements_in_phase2.txt` | untracked; authorised addition | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_evidence/initial/archived_build.txt` | untracked; authorised addition | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_evidence/initial/archived_verify.txt` | untracked; authorised addition | `f342f6fe94f07fccecd11d8b559580f72a14091918f404fd3daeff590f6681df` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_evidence/initial/baseline_preservation_results.json` | untracked; authorised addition | `a64686b1b12dfa9d2be7992f8d6a6ca3c024f16c4560ec1184d531fbb317029b` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_evidence/initial/combined_kernel_axiom_audit.txt` | untracked; authorised addition | `e131f4a105578c733c0c578eb7d4df9467d1f05fa59f89136514e9653f25e7e1` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_evidence/initial/compile_All.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_evidence/initial/compile_EntryPorts.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_evidence/initial/compile_OrbitReconstruction.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_evidence/initial/compile_OrbitReconstructionExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_evidence/initial/compile_SegmentPermutation.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_evidence/initial/d2_all_constant_statements.txt` | untracked; authorised addition | `5ea7ef800751ec07893613ce814f22857651769053e7dd622059e2f8e4c2ffc7` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_evidence/initial/d2_declaration_statements.txt` | untracked; authorised addition | `f6710585078269f8268ebc36ced17c9d2b622fe0d92c027064a3966fde628bbb` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_evidence/initial/d2_declarations.json` | untracked; authorised addition | `4ba5c11acf519f39dfbc620785c4ac141503656bec5f6b0c55cc40659aaabf49` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_evidence/initial/d2_kernel_axiom_audit.txt` | untracked; authorised addition | `f23a5947e31436f81ae73bbc9ddc2093187bd0d2ce4c23e519162f1868824f00` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_evidence/initial/d2_theorem_statements.txt` | untracked; authorised addition | `301aac0456790abb9aad9d5ec9aa07a1630c76054d927342ad7e5a6c1f3e8949` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_evidence/initial/initial_verification_run.txt` | untracked; authorised addition | `85fbf1676406e05d746b8e75ca1fa6915f54b5908c4d9e3beab3ca04de9b486f` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_evidence/initial/phase2_all_constant_statements.txt` | untracked; authorised addition | `514e35a9792a53c4ca3206418d81fdab4ef37152cf6c76ec2a0470356e0147b5` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_evidence/initial/phase2_build.txt` | untracked; authorised addition | `70b2b456e315e07d4d6f9fe6434cc13e2ec65a2ff0d8d43b4fd504e7e6720556` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_evidence/initial/phase2_declarations.json` | untracked; authorised addition | `cb73c93402a23003ce29b2e6eb3fa24afdf908e920f7c879db1efda0b0c71744` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_evidence/initial/phase2_kernel_axiom_audit.txt` | untracked; authorised addition | `38178f8f2c2bc858369e2d853a8e386f91055feed7dde2a94d8b115ceeef4d76` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_evidence/initial/phase2_theorem_statements.txt` | untracked; authorised addition | `8eb5028611a2a1503802ac71f1555124387d53ec503a6d285d9a2bdbbb365b0b` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_evidence/initial/toolchain_lake.txt` | untracked; authorised addition | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_evidence/initial/toolchain_lean.txt` | untracked; authorised addition | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_evidence/initial/verification_summary.json` | untracked; authorised addition | `81003ef93029214923ffe23f4b45ddbff00b6a9b1552c3bb4302482e67e40250` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_evidence/initial/verified_source_sha256.json` | untracked; authorised addition | `cc2934ffb303a8461eed607ec3a1b61416bc09dc3a9d000a8d76a92c1cee569a` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_evidence/initial_integrity_check.json` | untracked; authorised addition | `513ebd009c21d5bf1aac607d034972dedfa9ce28da0b76806f67dbe3c5263f5f` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_evidence/phase2_all_constant_statements.txt` | untracked; authorised addition | `3b611766497d33d3f6c84affd4bd342370f51a6cd71dc466543e5db6bdac7d66` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_evidence/phase2_build.txt` | untracked; authorised addition | `4694603a13fbb6bc89f88682fbb2034bfbe8f1afc035218345315c8848fda515` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_evidence/phase2_declarations.json` | untracked; authorised addition | `07aa4d1f1af16d917574a9ba77bb6699ed34eb1599a1efcfd701de5c9eec9a78` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_evidence/phase2_kernel_axiom_audit.txt` | untracked; authorised addition | `c8f828712b44add4936e4c3f2e26e93cc7a7855300e9d2d8a87e53375289a3cc` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_evidence/phase2_theorem_statements.txt` | untracked; authorised addition | `dc150ed056aa38056a93c87b5e1a0d8c2d9888ea3420461d8619baa95b3002e5` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_evidence/preservation_manifest.json` | untracked; authorised addition | `48a42e4cb655fee90fa9973fbefea832cb6e611a3fc9622ac3f129092d6a80f3` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_evidence/toolchain_lake.txt` | untracked; authorised addition | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_evidence/toolchain_lean.txt` | untracked; authorised addition | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_evidence/verification_run.txt` | untracked; authorised addition | `c224d570f8da0ac27162fd4c840e88e2bfaa9af7994c6c80a03021f8fe0705a1` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_evidence/verification_summary.json` | untracked; authorised addition | `1ce238bf8675b1fd8134532df36466793257ae8fa89a298a19e0a861cca03c73` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_evidence/verified_source_sha256.json` | untracked; authorised addition | `1238da54e22a798cb4b38e4ca3e61446d649ec7c26f55952bcf38340a3d97d62` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D3_report.md` | untracked; authorised addition | `e89fc05e424e2d9c6f5875dc7b2e65abcd6d05db4223ca74416fd38c233bf801` | specification / report / release documentation | Accepted milestone specification/report or required closure/release document; retain.  |
| `docs/phase2_D4_implementation_plan.md` | untracked; authorised addition | `8c4dca5c46be7e0211c7f3aaa1e6eb8598422f5935004e18c6fe7c5ce914083e` | specification / report / release documentation | Accepted milestone specification/report or required closure/release document; retain.  |
| `docs/phase2_D4_mathematical_specification.md` | untracked; authorised addition | `ec6b3af7749f391643ca37db66d93329c0d40e987ab455ebb96542e9e6196135` | specification / report / release documentation | Accepted milestone specification/report or required closure/release document; retain.  |
| `docs/phase2_D4b_evidence/checkpoint1/ArchiveStatementChecks.lean` | untracked; authorised addition | `79ce3d27b3855ab980babd71c5373cc62fe16327ca8f4c10e6f08f741035f2d5` | Lean mathematical source / audit probe | Accepted mathematical source or kernel verification probe; retain exact bytes.  |
| `docs/phase2_D4b_evidence/checkpoint1/ArchiveStatementChecks.txt` | untracked; authorised addition | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint1/Phase2AllConstantChecks.lean` | untracked; authorised addition | `64eeb953207b9da8076ba80a18ef95edb02d01203728f38b49a2c659bf0fbeab` | Lean mathematical source / audit probe | Accepted mathematical source or kernel verification probe; retain exact bytes.  |
| `docs/phase2_D4b_evidence/checkpoint1/Phase2AllConstantChecks.txt` | untracked; authorised addition | `c9bca2bba65f21bb03d03ae3d1a65cb9409218bc4927133d6626239fc71ece64` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint1/Phase2StatementChecks.lean` | untracked; authorised addition | `aeda9167dbc823b992f0be0281a3b6da9a68e18dd9605ddcf392ec9abcb65e67` | Lean mathematical source / audit probe | Accepted mathematical source or kernel verification probe; retain exact bytes.  |
| `docs/phase2_D4b_evidence/checkpoint1/Phase2StatementChecks.txt` | untracked; authorised addition | `e9d473a362e5c397351963a7ee3cbf1ea517d0af8aa7e5c4e5c3001ea9f75d09` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint1/archived_build.txt` | untracked; authorised addition | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint1/combined_kernel_audit.txt` | untracked; authorised addition | `40cecf7ed47270fa6fe0795937ff6d57d177a6dae03ab6406ec7eca8149bbf54` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint1/compile_All.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint1/compile_EntryPorts.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint1/compile_IntervalBoundingBox.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint1/compile_IntervalBoundingBoxExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint1/compile_IntervalGeometry.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint1/compile_IntervalSupportReconstruction.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint1/compile_LocalSwitch.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint1/compile_OrbitReconstruction.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint1/compile_OrbitReconstructionExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint1/compile_SegmentPermutation.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint1/d4b_all_constant_statements.txt` | untracked; authorised addition | `d618fc421f7f7a758cdd4d32c8e3d09f540f0c9c6ea4e25787089ee159938c6f` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint1/d4b_declarations.json` | untracked; authorised addition | `9d7a6d331b16a23784576360df215db41a9dce822ac0f61162dfab719b54d7cd` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint1/d4b_kernel_axiom_audit.txt` | untracked; authorised addition | `fa2a1e66b0a98269e800c7466fbd101be23166751a850162531dcb6ffbba823c` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint1/d4b_theorem_statements.txt` | untracked; authorised addition | `875c80469a70a3e63cc97555ad42e564807d8e3cd18f04dca66c90bbd5c742c8` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint1/lake_version.txt` | untracked; authorised addition | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint1/lean_version.txt` | untracked; authorised addition | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint1/phase2_build.txt` | untracked; authorised addition | `bc107f3c0503bf2eeb246ed57c577d0f27b7676c5735b5f05e0000921f351db6` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint1/phase2_declarations.json` | untracked; authorised addition | `d575a14c5ec0b6ae2fbd3306651a1ceaebe709fbdef8cc075bf1adaeb3f795af` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint1/verification_summary.json` | untracked; authorised addition | `10a559dd4e903c5b0134360ebbcd6205f29601aaa40c73953ef1b795e4537135` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint1/verified_source_sha256.json` | untracked; authorised addition | `878cd216c30cca24974d3312835165c93e84d5b2170376422fb0d84636ee9839` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint2/ArchiveStatementChecks.lean` | untracked; authorised addition | `79ce3d27b3855ab980babd71c5373cc62fe16327ca8f4c10e6f08f741035f2d5` | Lean mathematical source / audit probe | Accepted mathematical source or kernel verification probe; retain exact bytes.  |
| `docs/phase2_D4b_evidence/checkpoint2/ArchiveStatementChecks.txt` | untracked; authorised addition | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint2/Phase2AllConstantChecks.lean` | untracked; authorised addition | `cface607315dbcc0be241fe4a137f678ab8fed5320ba9532c7b10c0a643df38a` | Lean mathematical source / audit probe | Accepted mathematical source or kernel verification probe; retain exact bytes.  |
| `docs/phase2_D4b_evidence/checkpoint2/Phase2AllConstantChecks.txt` | untracked; authorised addition | `4aa8e13a9fa8f8d5af18af8189dd97f8475b7ce3295cc947f960da0d4de00e7b` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint2/Phase2StatementChecks.lean` | untracked; authorised addition | `c795cbc004d46e90f94972d1e6decfefe5e9a7e87917ab25a80ce2d206cd1c08` | Lean mathematical source / audit probe | Accepted mathematical source or kernel verification probe; retain exact bytes.  |
| `docs/phase2_D4b_evidence/checkpoint2/Phase2StatementChecks.txt` | untracked; authorised addition | `9b86714f1e0f6f503aa60cb62c98641efaaa8839118d7e87fb8dcc02cdb5cac5` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint2/archived_build.txt` | untracked; authorised addition | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint2/combined_kernel_audit.txt` | untracked; authorised addition | `76d74edb8f964da5a34449db701144b16d7fe26e5976f12116d8f9ad8d6a0ff3` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint2/compile_All.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint2/compile_CurrentPermutation.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint2/compile_EntryPorts.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint2/compile_IntervalBoundingBox.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint2/compile_IntervalBoundingBoxExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint2/compile_IntervalGeometry.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint2/compile_IntervalSupportReconstruction.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint2/compile_LocalSwitch.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint2/compile_LocalSwitchExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint2/compile_OrbitReconstruction.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint2/compile_OrbitReconstructionExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint2/compile_SegmentPermutation.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint2/d4b_all_constant_statements.txt` | untracked; authorised addition | `df2bca68bab17db39a02bb440025e6f6fcc6288905d71e498317c36aac649562` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint2/d4b_declarations.json` | untracked; authorised addition | `532046a1fa1eb2124b1764401ecf7082f20b3852f2db529ff24d7945c578d503` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint2/d4b_kernel_axiom_audit.txt` | untracked; authorised addition | `db187df613f9b1f91eb3d35a613b16a0c5bf24e84e63fb04e8acf664d74751ed` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint2/d4b_theorem_statements.txt` | untracked; authorised addition | `b38ee1656ed164d98c4bfd2e09c139c9e2868d5a35bba10455c70ab6ef0d1a5e` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint2/lake_version.txt` | untracked; authorised addition | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint2/lean_version.txt` | untracked; authorised addition | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint2/phase2_build.txt` | untracked; authorised addition | `8d1ccace00805b378056eaad621b64152314e0f95295c1b98b038eb612d964c7` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint2/phase2_declarations.json` | untracked; authorised addition | `8a19f51fa3abeae7a83a0f0aba9bb0abe869c3c93e33df61ff17d927888eda0f` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint2/verification_summary.json` | untracked; authorised addition | `af2809342a00a3d09ffb0d6f7cb0cb4f367159f6ad8a5e4be62c7022335a37d0` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint2/verified_source_sha256.json` | untracked; authorised addition | `06c4cbbfaf174dd8a2b9686fde3a8cec2aea56fad847107bcfd5a902ba16d753` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint3/ArchiveStatementChecks.lean` | untracked; authorised addition | `79ce3d27b3855ab980babd71c5373cc62fe16327ca8f4c10e6f08f741035f2d5` | Lean mathematical source / audit probe | Accepted mathematical source or kernel verification probe; retain exact bytes.  |
| `docs/phase2_D4b_evidence/checkpoint3/ArchiveStatementChecks.txt` | untracked; authorised addition | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint3/Phase2AllConstantChecks.lean` | untracked; authorised addition | `8e615d8ca107f37cb4c4c75c111acbc3cc03f3e827ea8394d8ac311c0187cd69` | Lean mathematical source / audit probe | Accepted mathematical source or kernel verification probe; retain exact bytes.  |
| `docs/phase2_D4b_evidence/checkpoint3/Phase2AllConstantChecks.txt` | untracked; authorised addition | `a5bc8dd8fce62a23f282922645414af0668c7f7d53db5ba22de311cd158c6b5f` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint3/Phase2StatementChecks.lean` | untracked; authorised addition | `7f5336b6e0586b61e04bee3006be1b9a7e0df33ceaf8b7ffc6fa56965f2d6f09` | Lean mathematical source / audit probe | Accepted mathematical source or kernel verification probe; retain exact bytes.  |
| `docs/phase2_D4b_evidence/checkpoint3/Phase2StatementChecks.txt` | untracked; authorised addition | `5d1f1b638dec9260e8242f0b5c9c22b5b48b7e410bcb7b38a34b14e6bf638354` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint3/archived_build.txt` | untracked; authorised addition | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint3/combined_kernel_audit.txt` | untracked; authorised addition | `08dc7fb000aa0ae138c104cb959bfdf343a7cfffb01dd823bb62323cea1eb211` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint3/compile_All.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint3/compile_CurrentPermutation.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint3/compile_EntryPorts.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint3/compile_IntervalBoundingBox.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint3/compile_IntervalBoundingBoxExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint3/compile_IntervalGeometry.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint3/compile_IntervalSupportReconstruction.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint3/compile_LocalSwitch.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint3/compile_LocalSwitchExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint3/compile_OrbitReconstruction.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint3/compile_OrbitReconstructionExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint3/compile_SegmentPermutation.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint3/compile_SwitchFactorisation.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint3/d4b_all_constant_statements.txt` | untracked; authorised addition | `84fef0cd4f109b5da6b7a4e6f9975a9b667ff386927347a99f2f049638f20890` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint3/d4b_declarations.json` | untracked; authorised addition | `bc84ff1de6be0baa89a9f1c816e442e9d9f42add83a0f48901a482c9fd6709ac` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint3/d4b_kernel_axiom_audit.txt` | untracked; authorised addition | `77a6f583ba4d6112e5365529b22ee740cbcf9c92cbe07197e59db7afe81ae7ec` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint3/d4b_theorem_statements.txt` | untracked; authorised addition | `efe4c2b3b5c298c277af220db676284e919112a45180771481202055178b33a5` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint3/lake_version.txt` | untracked; authorised addition | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint3/lean_version.txt` | untracked; authorised addition | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint3/phase2_build.txt` | untracked; authorised addition | `90b8b5bf8666433daa817f01e394b76d117c1417399415819bd6c20c2c6cb52a` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint3/phase2_declarations.json` | untracked; authorised addition | `f4963a6c28ff21105a6b8ddf327f4c969688d64fb30efab9a49421ab568350d7` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint3/verification_summary.json` | untracked; authorised addition | `594f1e0c48bee750a21cbf23ad2d6f4343a968b0190cb8d94fc0e581ec05d6f2` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint3/verified_source_sha256.json` | untracked; authorised addition | `d6dbbb4037148189ad1bd69fab38fab8122687eacc9069e22af2957c49f56df7` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint4/ArchiveStatementChecks.lean` | untracked; authorised addition | `79ce3d27b3855ab980babd71c5373cc62fe16327ca8f4c10e6f08f741035f2d5` | Lean mathematical source / audit probe | Accepted mathematical source or kernel verification probe; retain exact bytes.  |
| `docs/phase2_D4b_evidence/checkpoint4/ArchiveStatementChecks.txt` | untracked; authorised addition | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint4/Phase2AllConstantChecks.lean` | untracked; authorised addition | `8eb629c333926d968b6f17c6ef62a3b20f60163e2d7bb69377cbdd4c75699b1e` | Lean mathematical source / audit probe | Accepted mathematical source or kernel verification probe; retain exact bytes.  |
| `docs/phase2_D4b_evidence/checkpoint4/Phase2AllConstantChecks.txt` | untracked; authorised addition | `959050814f47098c04458133ed883df6fd7c7e7b310fac26b1d7159b95b111cc` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint4/Phase2StatementChecks.lean` | untracked; authorised addition | `03f14037fb756a689aca0aea846eb6eafc619d1d62a2a613bb45d86f15fe29f3` | Lean mathematical source / audit probe | Accepted mathematical source or kernel verification probe; retain exact bytes.  |
| `docs/phase2_D4b_evidence/checkpoint4/Phase2StatementChecks.txt` | untracked; authorised addition | `ff7ed781df23b12b0ca52ed6548b3b7354dfbec22302f6cbf7ed6830334b43a3` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint4/archived_build.txt` | untracked; authorised addition | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint4/combined_kernel_audit.txt` | untracked; authorised addition | `a2b2e08ff14acd68a4e08ddb47d78213741c1e9d322a17d997da479ab66e54ea` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint4/compile_All.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint4/compile_CurrentPermutation.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint4/compile_EntryPorts.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint4/compile_IntervalBoundingBox.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint4/compile_IntervalBoundingBoxExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint4/compile_IntervalGeometry.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint4/compile_IntervalSupportReconstruction.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint4/compile_LocalSwitch.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint4/compile_LocalSwitchExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint4/compile_OrbitReconstruction.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint4/compile_OrbitReconstructionExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint4/compile_SegmentPermutation.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint4/compile_SwitchCompatibility.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint4/compile_SwitchFactorisation.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint4/d4b_all_constant_statements.txt` | untracked; authorised addition | `c18a3174c5466251a1035247c24d6e3a37c74266a95753338e9c1f1d43fecbf6` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint4/d4b_declarations.json` | untracked; authorised addition | `80d33377d1dff356935abfdc5936a64a4500f0dbf6c6836bdad11ce74736d2d5` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint4/d4b_kernel_axiom_audit.txt` | untracked; authorised addition | `82be88a71ea9139921ce338a7fa986652b112cb00b806e7ef56cf50f9d500464` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint4/d4b_theorem_statements.txt` | untracked; authorised addition | `7225869ae03b5d6b03139a45c05a3074a96c6799eea93de62397809d1e7fb8a6` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint4/lake_version.txt` | untracked; authorised addition | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint4/lean_version.txt` | untracked; authorised addition | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint4/phase2_build.txt` | untracked; authorised addition | `463baed833c6278aa7968c00a9809d897a7f66d300e55fb9eab0fbe16ce7f00a` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint4/phase2_declarations.json` | untracked; authorised addition | `5e68c35bcdf37317dfc20308b09730f852db830ae851edce4485ecaf4f97c533` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint4/verification_summary.json` | untracked; authorised addition | `da00d629f544662d6da9f950425eb582e41232fdc03d5b4aa363a007a070c726` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/checkpoint4/verified_source_sha256.json` | untracked; authorised addition | `5227b37529c257ef43f7afab4c092363fa61bd2d1d2520d5d5e51b1162fe8a7a` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/ArchiveStatementChecks.lean` | untracked; authorised addition | `79ce3d27b3855ab980babd71c5373cc62fe16327ca8f4c10e6f08f741035f2d5` | Lean mathematical source / audit probe | Accepted mathematical source or kernel verification probe; retain exact bytes.  |
| `docs/phase2_D4b_evidence/final/ArchiveStatementChecks.txt` | untracked; authorised addition | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/Phase2AllConstantChecks.lean` | untracked; authorised addition | `359b609335b73315d8ebde8a7e78baa150c6c7f931f3462f16089fb14723ed4c` | Lean mathematical source / audit probe | Accepted mathematical source or kernel verification probe; retain exact bytes.  |
| `docs/phase2_D4b_evidence/final/Phase2AllConstantChecks.txt` | untracked; authorised addition | `3673e9712dce28fc6ad586678507055e3feb2da682913ae6cd7a0472a5504da7` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/Phase2StatementChecks.lean` | untracked; authorised addition | `f795f515a62ab38aacf493c105b7428572d8bfb16383f04823174d036fc186cb` | Lean mathematical source / audit probe | Accepted mathematical source or kernel verification probe; retain exact bytes.  |
| `docs/phase2_D4b_evidence/final/Phase2StatementChecks.txt` | untracked; authorised addition | `d333e17ee4b86a785ec5a2a2a4e4673a8096b9df2cc3f735b0b079179670d029` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/archive_compile_AffectedPartition.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/archive_compile_AlternatingGraph.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/archive_compile_Basic.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/archive_compile_BoundingBox.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/archive_compile_BoundingBoxCounterexamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/archive_compile_BoundingBoxExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/archive_compile_BoundingBoxReconstruction.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/archive_compile_ComponentCardinality.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/archive_compile_Examples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/archive_compile_ExchangedArcGeometry.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/archive_compile_ExchangedCells.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/archive_compile_FiniteCardinality.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/archive_compile_FiniteCycles.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/archive_compile_GeometricExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/archive_compile_GeometricSkeleton.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/archive_compile_GeometricSupport.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/archive_compile_JoinSplitExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/archive_compile_JoinSplitIdentity.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/archive_compile_Lattice.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/archive_compile_LocalSurgery.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/archive_compile_Matching.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/archive_compile_OrbitCorrespondence.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/archive_compile_ReconstructionBijection.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/archive_compile_ReconstructionConnectivity.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/archive_compile_ReconstructionExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/archive_compile_SegmentExtraction.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/archive_compile_SegmentGeometry.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/archive_compile_SequentialRepairing.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/archive_compile_SurgeryComputation.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/archive_compile_TilingConnectivity.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/archive_compile_TruchetOrientation.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/archive_compile_TruchetTiles.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/archive_compile_TurmiteLean.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/archive_compile_UnaffectedComponents.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/archived_build.txt` | untracked; authorised addition | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/archived_kernel_audit.txt` | untracked; authorised addition | `efd742fc8d5eb637230020b10c97e7aaf91aa778d683381bd99aeb418eba68d5` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/archived_milestone_preservation.txt` | untracked; authorised addition | `247e6b0f93a9055ce9a21ee772f7ec2b783013ef105bfc2b9fb029be1ce3d610` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/archived_statement_checks.txt` | untracked; authorised addition | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/combined_kernel_audit.txt` | untracked; authorised addition | `b10c561352ad35436b80a21f251c073c5eef2538344e369d4cd253ade9f390ef` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/compile_All.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/compile_CurrentPermutation.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/compile_EntryPorts.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/compile_IntervalBoundingBox.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/compile_IntervalBoundingBoxExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/compile_IntervalGeometry.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/compile_IntervalSupportReconstruction.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/compile_LocalSwitch.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/compile_LocalSwitchExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/compile_OrbitReconstruction.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/compile_OrbitReconstructionExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/compile_SegmentPermutation.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/compile_SwitchCompatibility.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/compile_SwitchFactorisation.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/d4b_all_constant_statements.txt` | untracked; authorised addition | `5ab2bbfe485aba24b61068314eda9a554748a91438016328a2e9036e594b1b4c` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/d4b_declarations.json` | untracked; authorised addition | `172c8b25822c4395485aec9ed77a64886d0fb708ea46200acfaf3ce941864f94` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/d4b_kernel_axiom_audit.txt` | untracked; authorised addition | `846a773001b7a9a5397d81881c80957fc34da96331d3aaf52c60224db0879e34` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/d4b_theorem_statements.txt` | untracked; authorised addition | `63077247d4eb72c03afeb981938c4c69e05a4fcb20a02700be6c198384ee29c9` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/lake_version.txt` | untracked; authorised addition | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/lean_version.txt` | untracked; authorised addition | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/phase2_build.txt` | untracked; authorised addition | `e8beb3d094ffdbef3ee2a8380a3aff101973ad4b515dca774eb361b04a6a39a0` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/phase2_declarations.json` | untracked; authorised addition | `59454949927a181b56b2ffa229312314f187c2a87d49303a6fec6630594e7a2d` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/verification_summary.json` | untracked; authorised addition | `25c7039b56b453a0b65a379aff23ab1cb8246aa76c805e3d42eea2b7ff49b485` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final/verified_source_sha256.json` | untracked; authorised addition | `23406dc3129d2580fc5018c87febb0096548df66da227b205e2830315105dd44` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/final_integrity_check.json` | untracked; authorised addition | `7aa79fd284535255bc9531390c4760f0270b77010a8fc454abaf5d92a7f9dc66` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/physical_example_results.json` | untracked; authorised addition | `65556cb39fce486bef00ad6cb7ed84533f04697373a0336f31640e092f941681` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/ArchiveStatementChecks.lean` | untracked; authorised addition | `79ce3d27b3855ab980babd71c5373cc62fe16327ca8f4c10e6f08f741035f2d5` | Lean mathematical source / audit probe | Accepted mathematical source or kernel verification probe; retain exact bytes.  |
| `docs/phase2_D4b_evidence/preflight/ArchiveStatementChecks.txt` | untracked; authorised addition | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/Phase2AllConstantChecks.lean` | untracked; authorised addition | `3496edc7474df1aeec6d22f0a876958ce259c352ba16931fd103667d85a14dd0` | Lean mathematical source / audit probe | Accepted mathematical source or kernel verification probe; retain exact bytes.  |
| `docs/phase2_D4b_evidence/preflight/Phase2AllConstantChecks.txt` | untracked; authorised addition | `3b611766497d33d3f6c84affd4bd342370f51a6cd71dc466543e5db6bdac7d66` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/Phase2StatementChecks.lean` | untracked; authorised addition | `38de358e1ad099e262dcb51d8eb06670853f13ede5abef31d6d9208e8c8a9517` | Lean mathematical source / audit probe | Accepted mathematical source or kernel verification probe; retain exact bytes.  |
| `docs/phase2_D4b_evidence/preflight/Phase2StatementChecks.txt` | untracked; authorised addition | `dc150ed056aa38056a93c87b5e1a0d8c2d9888ea3420461d8619baa95b3002e5` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/archive_compile_AffectedPartition.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/archive_compile_AlternatingGraph.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/archive_compile_Basic.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/archive_compile_BoundingBox.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/archive_compile_BoundingBoxCounterexamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/archive_compile_BoundingBoxExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/archive_compile_BoundingBoxReconstruction.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/archive_compile_ComponentCardinality.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/archive_compile_Examples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/archive_compile_ExchangedArcGeometry.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/archive_compile_ExchangedCells.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/archive_compile_FiniteCardinality.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/archive_compile_FiniteCycles.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/archive_compile_GeometricExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/archive_compile_GeometricSkeleton.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/archive_compile_GeometricSupport.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/archive_compile_JoinSplitExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/archive_compile_JoinSplitIdentity.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/archive_compile_Lattice.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/archive_compile_LocalSurgery.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/archive_compile_Matching.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/archive_compile_OrbitCorrespondence.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/archive_compile_ReconstructionBijection.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/archive_compile_ReconstructionConnectivity.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/archive_compile_ReconstructionExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/archive_compile_SegmentExtraction.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/archive_compile_SegmentGeometry.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/archive_compile_SequentialRepairing.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/archive_compile_SurgeryComputation.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/archive_compile_TilingConnectivity.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/archive_compile_TruchetOrientation.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/archive_compile_TruchetTiles.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/archive_compile_TurmiteLean.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/archive_compile_UnaffectedComponents.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/archived_build.txt` | untracked; authorised addition | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/archived_kernel_audit.txt` | untracked; authorised addition | `efd742fc8d5eb637230020b10c97e7aaf91aa778d683381bd99aeb418eba68d5` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/archived_milestone_preservation.txt` | untracked; authorised addition | `247e6b0f93a9055ce9a21ee772f7ec2b783013ef105bfc2b9fb029be1ce3d610` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/archived_statement_checks.txt` | untracked; authorised addition | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/combined_kernel_audit.txt` | untracked; authorised addition | `a1b7c6d7bb845c0fbe631c4337d6e11c87f56bb265131fe8a4ee8302840af04f` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/compile_All.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/compile_EntryPorts.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/compile_IntervalBoundingBox.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/compile_IntervalBoundingBoxExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/compile_IntervalGeometry.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/compile_IntervalSupportReconstruction.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/compile_OrbitReconstruction.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/compile_OrbitReconstructionExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/compile_SegmentPermutation.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/d4b_all_constant_statements.txt` | untracked; authorised addition | `01ba4719c80b6fe911b091a7c05124b64eeece964e09c058ef8f9805daca546b` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/d4b_declarations.json` | untracked; authorised addition | `37517e5f3dc66819f61f5a7bb8ace1921282415f10551d2defa5c3eb0985b570` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/d4b_kernel_axiom_audit.txt` | untracked; authorised addition | `01ba4719c80b6fe911b091a7c05124b64eeece964e09c058ef8f9805daca546b` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/d4b_theorem_statements.txt` | untracked; authorised addition | `01ba4719c80b6fe911b091a7c05124b64eeece964e09c058ef8f9805daca546b` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/lake_version.txt` | untracked; authorised addition | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/lean_version.txt` | untracked; authorised addition | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/phase2_build.txt` | untracked; authorised addition | `4694603a13fbb6bc89f88682fbb2034bfbe8f1afc035218345315c8848fda515` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/phase2_declarations.json` | untracked; authorised addition | `07aa4d1f1af16d917574a9ba77bb6699ed34eb1599a1efcfd701de5c9eec9a78` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/verification_summary.json` | untracked; authorised addition | `4d2866d7a97dbe3d2484c45d0c96bc391f597ab370779a2aa6a1809c95996c9e` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preflight/verified_source_sha256.json` | untracked; authorised addition | `89119c0d87bdc5c093c74eba7c5983b58af923930c253244dd1ec4fa20f8243f` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_evidence/preservation_manifest.json` | untracked; authorised addition | `bc69ec715385d7a847728503bcea8be2298d6f4c6edf66ee52c13fa2e3f37c3a` | historical milestone evidence | Accepted exact historical output/inventory, including duplication; retain unchanged.  |
| `docs/phase2_D4b_report.md` | untracked; authorised addition | `656cd5758d8374fcef0b4ae3b6d6c1a1165285af9f5185e639001d24c8969618` | specification / report / release documentation | Accepted milestone specification/report or required closure/release document; retain.  |
| `docs/phase2_archive_preparation_report.md` | untracked; authorised addition | `detached; see machine index` | specification / report / release documentation | Accepted milestone specification/report or required closure/release document; retain. Digest detached in machine index to avoid cyclic finalisation hashes. |
| `docs/phase2_archive_staging_manifest.md` | untracked; authorised addition | `detached; see machine index` | specification / report / release documentation | Accepted milestone specification/report or required closure/release document; retain. Digest detached in machine index to avoid cyclic finalisation hashes. |
| `docs/phase2_closure_evidence/archive_payload_manifest.json` | untracked; authorised addition | `detached; see machine index` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately. Digest detached in machine index to avoid cyclic finalisation hashes. |
| `docs/phase2_closure_evidence/audit_archive.py` | untracked; authorised addition | `488d5f63fe381b662f516b9968eb9a9222022893dc8e00a0f2c0315812f0372b` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/catalogue_declarations.json` | untracked; authorised addition | `f6066bcb995f9c520bf58d75737726b3437a4aacd4a49a2abd0546437cde56b6` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/cold_rebuild_precheck.json` | untracked; authorised addition | `1c5ed6509238917e581fab9e2f030f668eefd476956c62805cb158951d929029` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/final_state.json` | untracked; authorised addition | `detached; see machine index` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately. Digest detached in machine index to avoid cyclic finalisation hashes. |
| `docs/phase2_closure_evidence/live/ArchiveStatementChecks.lean` | untracked; authorised addition | `79ce3d27b3855ab980babd71c5373cc62fe16327ca8f4c10e6f08f741035f2d5` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/ArchiveStatementChecks.txt` | untracked; authorised addition | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/Phase2AllConstantChecks.lean` | untracked; authorised addition | `359b609335b73315d8ebde8a7e78baa150c6c7f931f3462f16089fb14723ed4c` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/Phase2AllConstantChecks.txt` | untracked; authorised addition | `3673e9712dce28fc6ad586678507055e3feb2da682913ae6cd7a0472a5504da7` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/Phase2StatementChecks.lean` | untracked; authorised addition | `f795f515a62ab38aacf493c105b7428572d8bfb16383f04823174d036fc186cb` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/Phase2StatementChecks.txt` | untracked; authorised addition | `d333e17ee4b86a785ec5a2a2a4e4673a8096b9df2cc3f735b0b079179670d029` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/aggregate_build.txt` | untracked; authorised addition | `4681a08273185295e24199796e9ac24ff6b51ad79e6303cff0ccd142e5477488` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/archived_build.txt` | untracked; authorised addition | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/archived_kernel_audit.txt` | untracked; authorised addition | `efd742fc8d5eb637230020b10c97e7aaf91aa778d683381bd99aeb418eba68d5` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/archived_milestone_preservation.txt` | untracked; authorised addition | `247e6b0f93a9055ce9a21ee772f7ec2b783013ef105bfc2b9fb029be1ce3d610` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/archived_statement_checks.txt` | untracked; authorised addition | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/combined_kernel_audit.txt` | untracked; authorised addition | `b10c561352ad35436b80a21f251c073c5eef2538344e369d4cd253ade9f390ef` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_AffectedPartition.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_AlternatingGraph.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_Basic.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_BoundingBox.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_BoundingBoxCounterexamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_BoundingBoxExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_BoundingBoxReconstruction.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_ComponentCardinality.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_Examples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_ExchangedArcGeometry.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_ExchangedCells.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_FiniteCardinality.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_FiniteCycles.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_GeometricExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_GeometricSkeleton.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_GeometricSupport.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_JoinSplitExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_JoinSplitIdentity.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_Lattice.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_LocalSurgery.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_Matching.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_OrbitCorrespondence.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_Phase2_All.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_Phase2_CurrentPermutation.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_Phase2_EntryPorts.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_Phase2_IntervalBoundingBox.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_Phase2_IntervalBoundingBoxExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_Phase2_IntervalGeometry.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_Phase2_IntervalSupportReconstruction.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_Phase2_LocalSwitch.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_Phase2_LocalSwitchExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_Phase2_OrbitReconstruction.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_Phase2_OrbitReconstructionExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_Phase2_SegmentPermutation.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_Phase2_SwitchCompatibility.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_Phase2_SwitchFactorisation.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_ReconstructionBijection.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_ReconstructionConnectivity.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_ReconstructionExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_SegmentExtraction.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_SegmentGeometry.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_SequentialRepairing.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_SurgeryComputation.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_TilingConnectivity.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_TruchetOrientation.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_TruchetTiles.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_UnaffectedComponents.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/lake_version.txt` | untracked; authorised addition | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/lean_version.txt` | untracked; authorised addition | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/live/verification_summary.json` | untracked; authorised addition | `e189848e688de377832adbc30776201b250d65d17f2540f2b236763d2a9f3c0e` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/mathematical_claim_register.json` | untracked; authorised addition | `fa1fb41dc8def2b655db6e6ce599048c834bdab35754272950ef322be51e80c6` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/payload_sync_check.json` | untracked; authorised addition | `detached; see machine index` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately. Digest detached in machine index to avoid cyclic finalisation hashes. |
| `docs/phase2_closure_evidence/preflight_capture_incident.json` | untracked; authorised addition | `4d4b648fb8b38340eb020263f85be9ed29412b9c56778950e29eb3cb116ecf74` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/preflight_manifest.json` | untracked; authorised addition | `f6ead8b8295492e6522e7c17605b12d985f4f66671094f477da1d8a48ab483c3` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/principal_declaration_index.json` | untracked; authorised addition | `fe9bc11fb3e68aa4c00662376068cfe5b763b32b347f07fc4033f5769dd0997a` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/reference_manifest.json` | untracked; authorised addition | `b7d82dd31ec9f14ce4a319539ed7ab89f846fa76fcbbe3079f9f721188363111` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/ArchiveStatementChecks.lean` | untracked; authorised addition | `79ce3d27b3855ab980babd71c5373cc62fe16327ca8f4c10e6f08f741035f2d5` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/ArchiveStatementChecks.txt` | untracked; authorised addition | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/Phase2AllConstantChecks.lean` | untracked; authorised addition | `359b609335b73315d8ebde8a7e78baa150c6c7f931f3462f16089fb14723ed4c` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/Phase2AllConstantChecks.txt` | untracked; authorised addition | `3673e9712dce28fc6ad586678507055e3feb2da682913ae6cd7a0472a5504da7` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/Phase2StatementChecks.lean` | untracked; authorised addition | `f795f515a62ab38aacf493c105b7428572d8bfb16383f04823174d036fc186cb` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/Phase2StatementChecks.txt` | untracked; authorised addition | `d333e17ee4b86a785ec5a2a2a4e4673a8096b9df2cc3f735b0b079179670d029` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/aggregate_build.txt` | untracked; authorised addition | `4681a08273185295e24199796e9ac24ff6b51ad79e6303cff0ccd142e5477488` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/archived_build.txt` | untracked; authorised addition | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/archived_kernel_audit.txt` | untracked; authorised addition | `efd742fc8d5eb637230020b10c97e7aaf91aa778d683381bd99aeb418eba68d5` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/archived_milestone_preservation.txt` | untracked; authorised addition | `247e6b0f93a9055ce9a21ee772f7ec2b783013ef105bfc2b9fb029be1ce3d610` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/archived_statement_checks.txt` | untracked; authorised addition | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/combined_kernel_audit.txt` | untracked; authorised addition | `b10c561352ad35436b80a21f251c073c5eef2538344e369d4cd253ade9f390ef` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_AffectedPartition.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_AlternatingGraph.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_Basic.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_BoundingBox.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_BoundingBoxCounterexamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_BoundingBoxExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_BoundingBoxReconstruction.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_ComponentCardinality.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_Examples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_ExchangedArcGeometry.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_ExchangedCells.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_FiniteCardinality.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_FiniteCycles.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_GeometricExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_GeometricSkeleton.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_GeometricSupport.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_JoinSplitExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_JoinSplitIdentity.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_Lattice.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_LocalSurgery.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_Matching.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_OrbitCorrespondence.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_Phase2_All.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_Phase2_CurrentPermutation.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_Phase2_EntryPorts.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_Phase2_IntervalBoundingBox.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_Phase2_IntervalBoundingBoxExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_Phase2_IntervalGeometry.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_Phase2_IntervalSupportReconstruction.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_Phase2_LocalSwitch.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_Phase2_LocalSwitchExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_Phase2_OrbitReconstruction.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_Phase2_OrbitReconstructionExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_Phase2_SegmentPermutation.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_Phase2_SwitchCompatibility.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_Phase2_SwitchFactorisation.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_ReconstructionBijection.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_ReconstructionConnectivity.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_ReconstructionExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_SegmentExtraction.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_SegmentGeometry.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_SequentialRepairing.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_SurgeryComputation.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_TilingConnectivity.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_TruchetOrientation.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_TruchetTiles.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_UnaffectedComponents.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/lake_version.txt` | untracked; authorised addition | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/lean_version.txt` | untracked; authorised addition | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated/verification_summary.json` | untracked; authorised addition | `6415c71474ef3ce435417ab9c68093ad4581326951d62f87aa5c67e531450c4b` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/ArchiveStatementChecks.lean` | untracked; authorised addition | `79ce3d27b3855ab980babd71c5373cc62fe16327ca8f4c10e6f08f741035f2d5` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/ArchiveStatementChecks.txt` | untracked; authorised addition | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/Phase2AllConstantChecks.lean` | untracked; authorised addition | `359b609335b73315d8ebde8a7e78baa150c6c7f931f3462f16089fb14723ed4c` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/Phase2AllConstantChecks.txt` | untracked; authorised addition | `3673e9712dce28fc6ad586678507055e3feb2da682913ae6cd7a0472a5504da7` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/Phase2StatementChecks.lean` | untracked; authorised addition | `f795f515a62ab38aacf493c105b7428572d8bfb16383f04823174d036fc186cb` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/Phase2StatementChecks.txt` | untracked; authorised addition | `d333e17ee4b86a785ec5a2a2a4e4673a8096b9df2cc3f735b0b079179670d029` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/aggregate_build.txt` | untracked; authorised addition | `b7e9008a374caf2cf3e82375fe6c060bcf72853d9727df3662ff572d5f267d5d` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/archived_build.txt` | untracked; authorised addition | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/archived_kernel_audit.txt` | untracked; authorised addition | `efd742fc8d5eb637230020b10c97e7aaf91aa778d683381bd99aeb418eba68d5` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/archived_milestone_preservation.txt` | untracked; authorised addition | `247e6b0f93a9055ce9a21ee772f7ec2b783013ef105bfc2b9fb029be1ce3d610` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/archived_statement_checks.txt` | untracked; authorised addition | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/combined_kernel_audit.txt` | untracked; authorised addition | `b10c561352ad35436b80a21f251c073c5eef2538344e369d4cd253ade9f390ef` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_AffectedPartition.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_AlternatingGraph.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_Basic.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_BoundingBox.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_BoundingBoxCounterexamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_BoundingBoxExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_BoundingBoxReconstruction.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_ComponentCardinality.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_Examples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_ExchangedArcGeometry.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_ExchangedCells.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_FiniteCardinality.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_FiniteCycles.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_GeometricExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_GeometricSkeleton.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_GeometricSupport.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_JoinSplitExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_JoinSplitIdentity.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_Lattice.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_LocalSurgery.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_Matching.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_OrbitCorrespondence.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_Phase2_All.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_Phase2_CurrentPermutation.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_Phase2_EntryPorts.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_Phase2_IntervalBoundingBox.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_Phase2_IntervalBoundingBoxExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_Phase2_IntervalGeometry.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_Phase2_IntervalSupportReconstruction.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_Phase2_LocalSwitch.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_Phase2_LocalSwitchExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_Phase2_OrbitReconstruction.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_Phase2_OrbitReconstructionExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_Phase2_SegmentPermutation.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_Phase2_SwitchCompatibility.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_Phase2_SwitchFactorisation.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_ReconstructionBijection.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_ReconstructionConnectivity.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_ReconstructionExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_SegmentExtraction.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_SegmentGeometry.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_SequentialRepairing.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_SurgeryComputation.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_TilingConnectivity.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_TruchetOrientation.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_TruchetTiles.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_UnaffectedComponents.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/lake_version.txt` | untracked; authorised addition | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/lean_version.txt` | untracked; authorised addition | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocated_clean/verification_summary.json` | untracked; authorised addition | `6b01bc5781dde2e5df6e9edf73d20c0b786aa0c2ee620c58de0bf0f30d90085d` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/relocation_state.json` | untracked; authorised addition | `8afe7f846f9cb82698103883b6367b2032b1e1a97071f6a2ccac18d8a3a3a64f` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_evidence/whitespace_precheck.json` | untracked; authorised addition | `d0161cd87981ac827decb15b4d95905db326bc52978a9057fdbbf5ebff85f2f1` | closure verification / metadata | Preserve closure audits and required release metadata; prior changed controls retained separately.  |
| `docs/phase2_closure_manuscript_correspondence.md` | untracked; authorised addition | `83e3ead9f18f5e95b41f0c1c82adece3a791a221c77c53b878f04c0a3e4c598f` | specification / report / release documentation | Accepted milestone specification/report or required closure/release document; retain.  |
| `docs/phase2_closure_reconciliation_issues.md` | untracked; authorised addition | `59429a78c1b1b4afa163e3b337ced5a362e5db56994be053bb10f2f098c9b683` | specification / report / release documentation | Accepted milestone specification/report or required closure/release document; retain.  |
| `docs/phase2_formal_theorem_catalogue.md` | untracked; authorised addition | `1bc2fd91820bd0e02135a9845da08c943dfb7a0811afe01f4a723798a38e8017` | specification / report / release documentation | Accepted milestone specification/report or required closure/release document; retain.  |
| `docs/phase2_initial_closure_report.md` | untracked; authorised addition | `2052bc9932e421a1fa1a24eafee6a575576c852f56e16806903da5dc81872d9b` | specification / report / release documentation | Accepted milestone specification/report or required closure/release document; retain.  |
| `docs/phase2_release_evidence/accepted_phase2_D4b_report.md.base64` | untracked; authorised addition | `ce7113a851835fa18a9a5db366e594643ae31e9b84c9dd283d79c2cfe7b2f3a7` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/accepted_phase2_archive_preparation_report.md.base64` | untracked; authorised addition | `616e8771ed047e81e9da3a37097f080e1a4c9e576714c4e87efa36aebcd49874` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/accepted_phase2_archive_staging_manifest.md.base64` | untracked; authorised addition | `dcaaa814c230e918a598e3a75127f263e9666478d8ab471c4b34496d1ac02cf9` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/audit_archive_before_release.py` | untracked; authorised addition | `adae330b5f74b28be16cb577e252271fedad6ca25446b13c089c032d9ff8393e` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/before_release_archive_payload_manifest.json` | untracked; authorised addition | `e49df1df9a8c45bc8128385b71f82c37f1dbf9b05285501394154ac0b7ae2408` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/before_release_final_state.json` | untracked; authorised addition | `29e2b96c67c88c3cd046361cd66dab39ef6c340a992b73095305ea2d910911d4` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/before_release_payload_sync_check.json` | untracked; authorised addition | `60f5f7a5be83e27975efc5e3565e2270d05bea55a2e7fdb1121fe733395309ef` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/commit_message.txt` | untracked; authorised addition | `d567cb085ad3ef7029e2f5072122b31ba357f212a426f257aa347f11e2252082` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/final_whitespace_check.json` | untracked; authorised addition | `599a25d51507a61e98e10862430603c8ba6ffbc2406ce10f0b380d833a012776` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/initial_release_integrity_check.json` | untracked; authorised addition | `0f5608fe9a4d87dada1ab2aae457d59e6be5f34aff5459ffa3f56f6c304b3c32` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/ArchiveStatementChecks.lean` | untracked; authorised addition | `79ce3d27b3855ab980babd71c5373cc62fe16327ca8f4c10e6f08f741035f2d5` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/ArchiveStatementChecks.txt` | untracked; authorised addition | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/Phase2AllConstantChecks.lean` | untracked; authorised addition | `359b609335b73315d8ebde8a7e78baa150c6c7f931f3462f16089fb14723ed4c` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/Phase2AllConstantChecks.txt` | untracked; authorised addition | `3673e9712dce28fc6ad586678507055e3feb2da682913ae6cd7a0472a5504da7` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/Phase2StatementChecks.lean` | untracked; authorised addition | `f795f515a62ab38aacf493c105b7428572d8bfb16383f04823174d036fc186cb` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/Phase2StatementChecks.txt` | untracked; authorised addition | `d333e17ee4b86a785ec5a2a2a4e4673a8096b9df2cc3f735b0b079179670d029` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/aggregate_build.txt` | untracked; authorised addition | `4681a08273185295e24199796e9ac24ff6b51ad79e6303cff0ccd142e5477488` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/archived_build.txt` | untracked; authorised addition | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/archived_kernel_audit.txt` | untracked; authorised addition | `efd742fc8d5eb637230020b10c97e7aaf91aa778d683381bd99aeb418eba68d5` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/archived_milestone_preservation.txt` | untracked; authorised addition | `247e6b0f93a9055ce9a21ee772f7ec2b783013ef105bfc2b9fb029be1ce3d610` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/archived_statement_checks.txt` | untracked; authorised addition | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/combined_kernel_audit.txt` | untracked; authorised addition | `b10c561352ad35436b80a21f251c073c5eef2538344e369d4cd253ade9f390ef` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/compile_TurmiteLean.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_AffectedPartition.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_AlternatingGraph.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_Basic.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_BoundingBox.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_BoundingBoxCounterexamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_BoundingBoxExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_BoundingBoxReconstruction.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_ComponentCardinality.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_Examples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_ExchangedArcGeometry.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_ExchangedCells.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_FiniteCardinality.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_FiniteCycles.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_GeometricExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_GeometricSkeleton.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_GeometricSupport.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_JoinSplitExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_JoinSplitIdentity.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_Lattice.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_LocalSurgery.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_Matching.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_OrbitCorrespondence.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_Phase2_All.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_Phase2_CurrentPermutation.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_Phase2_EntryPorts.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_Phase2_IntervalBoundingBox.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_Phase2_IntervalBoundingBoxExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_Phase2_IntervalGeometry.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_Phase2_IntervalSupportReconstruction.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_Phase2_LocalSwitch.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_Phase2_LocalSwitchExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_Phase2_OrbitReconstruction.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_Phase2_OrbitReconstructionExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_Phase2_SegmentPermutation.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_Phase2_SwitchCompatibility.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_Phase2_SwitchFactorisation.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_ReconstructionBijection.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_ReconstructionConnectivity.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_ReconstructionExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_SegmentExtraction.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_SegmentGeometry.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_SequentialRepairing.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_SurgeryComputation.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_TilingConnectivity.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_TruchetOrientation.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_TruchetTiles.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_UnaffectedComponents.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/lake_version.txt` | untracked; authorised addition | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/lean_version.txt` | untracked; authorised addition | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/live/verification_summary.json` | untracked; authorised addition | `e6ce7a7069117a82ed0a04e38237e8e549011f7d361f17f11c1cf4df1055dc47` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/pre_release_manifest.json` | untracked; authorised addition | `b7dd95baf73f285ffa84a118fbdcf9996f18f5e3a1618bd89b48fa1e9007ccf6` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/release_preservation_exception.json` | untracked; authorised addition | `105651631139873944abedd6e160a98f6dcd4ba59ddb91172155740463306ac3` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/ArchiveStatementChecks.lean` | untracked; authorised addition | `79ce3d27b3855ab980babd71c5373cc62fe16327ca8f4c10e6f08f741035f2d5` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/ArchiveStatementChecks.txt` | untracked; authorised addition | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/Phase2AllConstantChecks.lean` | untracked; authorised addition | `359b609335b73315d8ebde8a7e78baa150c6c7f931f3462f16089fb14723ed4c` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/Phase2AllConstantChecks.txt` | untracked; authorised addition | `3673e9712dce28fc6ad586678507055e3feb2da682913ae6cd7a0472a5504da7` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/Phase2StatementChecks.lean` | untracked; authorised addition | `f795f515a62ab38aacf493c105b7428572d8bfb16383f04823174d036fc186cb` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/Phase2StatementChecks.txt` | untracked; authorised addition | `d333e17ee4b86a785ec5a2a2a4e4673a8096b9df2cc3f735b0b079179670d029` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/aggregate_build.txt` | untracked; authorised addition | `07eda80323bf9a1ed817011653ed164cb86d2c795041be4eae97d3aaae109986` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/archived_build.txt` | untracked; authorised addition | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/archived_kernel_audit.txt` | untracked; authorised addition | `efd742fc8d5eb637230020b10c97e7aaf91aa778d683381bd99aeb418eba68d5` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/archived_milestone_preservation.txt` | untracked; authorised addition | `247e6b0f93a9055ce9a21ee772f7ec2b783013ef105bfc2b9fb029be1ce3d610` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/archived_statement_checks.txt` | untracked; authorised addition | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/combined_kernel_audit.txt` | untracked; authorised addition | `b10c561352ad35436b80a21f251c073c5eef2538344e369d4cd253ade9f390ef` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_AffectedPartition.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_AlternatingGraph.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_Basic.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_BoundingBox.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_BoundingBoxCounterexamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_BoundingBoxExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_BoundingBoxReconstruction.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_ComponentCardinality.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_Examples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_ExchangedArcGeometry.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_ExchangedCells.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_FiniteCardinality.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_FiniteCycles.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_GeometricExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_GeometricSkeleton.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_GeometricSupport.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_JoinSplitExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_JoinSplitIdentity.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_Lattice.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_LocalSurgery.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_Matching.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_OrbitCorrespondence.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_Phase2_All.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_Phase2_CurrentPermutation.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_Phase2_EntryPorts.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_Phase2_IntervalBoundingBox.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_Phase2_IntervalBoundingBoxExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_Phase2_IntervalGeometry.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_Phase2_IntervalSupportReconstruction.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_Phase2_LocalSwitch.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_Phase2_LocalSwitchExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_Phase2_OrbitReconstruction.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_Phase2_OrbitReconstructionExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_Phase2_SegmentPermutation.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_Phase2_SwitchCompatibility.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_Phase2_SwitchFactorisation.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_ReconstructionBijection.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_ReconstructionConnectivity.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_ReconstructionExamples.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_SegmentExtraction.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_SegmentGeometry.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_SequentialRepairing.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_SurgeryComputation.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_TilingConnectivity.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_TruchetOrientation.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_TruchetTiles.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_UnaffectedComponents.txt` | untracked; authorised addition | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/lake_version.txt` | untracked; authorised addition | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/lean_version.txt` | untracked; authorised addition | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocated_clean/verification_summary.json` | untracked; authorised addition | `dd52592f0ce58999926fd445bd1a67f145ad840c2c44583407e93fae2abeec07` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocation_cleanup.json` | untracked; authorised addition | `0eb3f2f56f993c05bd735eee2c7f7d1b70e384aef5b9bddcebbfefc2078fbc7a` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/relocation_precheck.json` | untracked; authorised addition | `f1b0e02e47af7e2ac88a07d37e56118ac9a5e371ff3cd3d2a41487137f262366` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/stage1_completion.json` | untracked; authorised addition | `b96291d32eab0e3c98d1174b0a8d7d6d8e143e1ea4cf0a969e3d1d209db02f2f` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/stage1_preservation_check.json` | untracked; authorised addition | `d5765e8db27e9d079c1d56b411072c03821daf80bf7a7017459568fc2c59e6c3` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/tag_message.txt` | untracked; authorised addition | `3d22e52e22cf3b51a747f89f93fd5e6d9dc5b098cd456fb0ad4cf1b8dd046e44` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/verify_archive_payload.py` | untracked; authorised addition | `4a20b624fa4be1f4487db32f8c2b9b2d5c99b86421e32c97c9fbc0a9856c7373` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_evidence/whitespace_classifier_incident.json` | untracked; authorised addition | `3a91121112751b14440d0ca7c9ff879fb447f4a4c926fd78d4085fc7ac8627c6` | release verification / integrity / provenance | Authorised release evidence or exact prior-version provenance; retain.  |
| `docs/phase2_release_integrity_note.md` | untracked; authorised addition | `117a6624d5ec5a79d7f35f3543db5890979095f9e155f26eaba3a315106870ee` | specification / report / release documentation | Accepted milestone specification/report or required closure/release document; retain.  |
| `docs/reconciliation_issues.md` | tracked, unchanged | `b8085661a2f1623cb544ca8c9077b4711207446553567c700b9e903a474258af` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/release_integrity_note.md` | tracked, unchanged | `8427fa485bf628a32b8217a7daa7cef6adde753a4c90b6f216a3697eb18ab540` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/theorem_statements.txt` | tracked, unchanged | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `docs/verification_log.txt` | tracked, unchanged | `f342f6fe94f07fccecd11d8b559580f72a14091918f404fd3daeff590f6681df` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `lake-manifest.json` | tracked, unchanged | `14b99eebecae7d07e05a9878e052c4a684502eb9d038f52919698a3f16ffa0ad` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `lakefile.toml` | tracked, unchanged | `88295d5b784eb5fb33ec00890277b486c4d8e720929c0cc2ff3e33bfc6724314` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `lean-toolchain` | tracked, unchanged | `d5edba4e4b8faad9c1baeadb265716d20d03be4d1a2647dc5e35b0c0325bea7b` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `scripts/KernelAudit.lean` | tracked, unchanged | `22db59888375a67c7980147738c87f1750f25372212b0b2aeafa6a266bff3438` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `scripts/TheoremStatements.lean` | tracked, unchanged | `558fcb037150ee35a9bebfb34c642dad3526894858684d2e83168a508d1c5656` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `scripts/generate_statement_checks.py` | tracked, unchanged | `3efb70c9ec6c3a45cbe0a83c9f860524e5a1c519e0887edf109328e624fd43de` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `scripts/phase2/KernelAudit.lean` | untracked; authorised addition | `bac673fa4e264192be897de7cc8a5071cc8988a430cc10dcf683eb5b69d2355f` | Lean mathematical source / audit probe | Accepted mathematical source or kernel verification probe; retain exact bytes.  |
| `scripts/verify.sh` | tracked, unchanged | `7a8be5977d7f14b0735907a47abf3dfcf054e93134e7ddcb4ffad0dd73655e88` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |
| `scripts/verify_phase2.py` | untracked; authorised addition | `dc703d10b7efc02401150093f013a66d36fc404579727537caa7874189d680f3` | historical verification infrastructure | Accepted verifier preserved unchanged; portable release audit is separate.  |
| `scripts/verify_phase2.sh` | untracked; authorised addition | `9756e3f92c849ccc5027d0f353695453f9f400f5360e91109d09f273b36d197f` | historical verification infrastructure | Accepted verifier preserved unchanged; portable release audit is separate.  |
| `scripts/verify_phase2_D4b.py` | untracked; authorised addition | `4a8ef939fd74626d920e8f2e0e669d1ca7c74a370376fc5682916740a06dea39` | historical verification infrastructure | Accepted verifier preserved unchanged; portable release audit is separate.  |
| `scripts/verify_preserved_milestones.py` | tracked, unchanged | `214eb030caa7ef925f1c4a8a5479798de2f54578e11d39c0155bc7b8e53dc40b` | inherited A–C2 archive | Committed bytes unchanged; preserve the existing archive history.  |

## Exclusions

| Path/class | Decision and reason |
|---|---|
| `.lake/**` | Exclude compiler caches, temporary export/copy, audit scratch and post-commit observations. |
| `.git/**` | Exclude local metadata; inherited/new Git objects are managed by Git. |
| `.DS_Store`, `*.olean`, `*.ilean`, `*.trace` | Exclude ignored Finder/build products. |
| Both protected reference trees | Read-only references; no content or metadata copied into the release. |
| Historical evidence and duplicate audits | Include; the user expressly approved retention. |

## Exact explicit staging procedure

After the working payload check and Stage 1 gates pass, stage only these **765 paths**. No broad add or inherited-file re-add is used.

```sh
git add -- \
  TurmiteLean/Phase2/All.lean \
  TurmiteLean/Phase2/CurrentPermutation.lean \
  TurmiteLean/Phase2/EntryPorts.lean \
  TurmiteLean/Phase2/IntervalBoundingBox.lean \
  TurmiteLean/Phase2/IntervalBoundingBoxExamples.lean \
  TurmiteLean/Phase2/IntervalGeometry.lean \
  TurmiteLean/Phase2/IntervalSupportReconstruction.lean \
  TurmiteLean/Phase2/LocalSwitch.lean \
  TurmiteLean/Phase2/LocalSwitchExamples.lean \
  TurmiteLean/Phase2/OrbitReconstruction.lean \
  TurmiteLean/Phase2/OrbitReconstructionExamples.lean \
  TurmiteLean/Phase2/SegmentPermutation.lean \
  TurmiteLean/Phase2/SwitchCompatibility.lean \
  TurmiteLean/Phase2/SwitchFactorisation.lean \
  docs/phase2_D0_implementation_plan.md \
  docs/phase2_D0_mathematical_specification.md \
  docs/phase2_D1_evidence/archive_kernel_audit_in_phase2.txt \
  docs/phase2_D1_evidence/archive_theorem_statements_in_phase2.txt \
  docs/phase2_D1_evidence/archived_build.txt \
  docs/phase2_D1_evidence/archived_verify.txt \
  docs/phase2_D1_evidence/auditor_self_check.txt \
  docs/phase2_D1_evidence/combined_kernel_axiom_audit.txt \
  docs/phase2_D1_evidence/compile_All.txt \
  docs/phase2_D1_evidence/compile_EntryPorts.txt \
  docs/phase2_D1_evidence/compile_SegmentPermutation.txt \
  docs/phase2_D1_evidence/final_integrity_check.json \
  docs/phase2_D1_evidence/phase2_all_constant_statements.txt \
  docs/phase2_D1_evidence/phase2_build.txt \
  docs/phase2_D1_evidence/phase2_declarations.json \
  docs/phase2_D1_evidence/phase2_kernel_axiom_audit.txt \
  docs/phase2_D1_evidence/phase2_theorem_statements.txt \
  docs/phase2_D1_evidence/preservation_manifest.json \
  docs/phase2_D1_evidence/toolchain_lake.txt \
  docs/phase2_D1_evidence/toolchain_lean.txt \
  docs/phase2_D1_evidence/verification_summary.json \
  docs/phase2_D1_evidence/verified_source_sha256.json \
  docs/phase2_D1_report.md \
  docs/phase2_D2_evidence/archive_kernel_audit_in_phase2.txt \
  docs/phase2_D2_evidence/archive_theorem_statements_in_phase2.txt \
  docs/phase2_D2_evidence/archived_build.txt \
  docs/phase2_D2_evidence/archived_verify.txt \
  docs/phase2_D2_evidence/baseline_preservation_results.json \
  docs/phase2_D2_evidence/combined_kernel_axiom_audit.txt \
  docs/phase2_D2_evidence/compile_All.txt \
  docs/phase2_D2_evidence/compile_EntryPorts.txt \
  docs/phase2_D2_evidence/compile_OrbitReconstruction.txt \
  docs/phase2_D2_evidence/compile_OrbitReconstructionExamples.txt \
  docs/phase2_D2_evidence/compile_SegmentPermutation.txt \
  docs/phase2_D2_evidence/d2_all_constant_statements.txt \
  docs/phase2_D2_evidence/d2_declaration_statements.txt \
  docs/phase2_D2_evidence/d2_declarations.json \
  docs/phase2_D2_evidence/d2_kernel_axiom_audit.txt \
  docs/phase2_D2_evidence/d2_theorem_statements.txt \
  docs/phase2_D2_evidence/final_git_status.txt \
  docs/phase2_D2_evidence/final_integrity_check.json \
  docs/phase2_D2_evidence/initial/archive_kernel_audit_in_phase2.txt \
  docs/phase2_D2_evidence/initial/archive_theorem_statements_in_phase2.txt \
  docs/phase2_D2_evidence/initial/archived_build.txt \
  docs/phase2_D2_evidence/initial/archived_verify.txt \
  docs/phase2_D2_evidence/initial/combined_kernel_axiom_audit.txt \
  docs/phase2_D2_evidence/initial/compile_All.txt \
  docs/phase2_D2_evidence/initial/compile_EntryPorts.txt \
  docs/phase2_D2_evidence/initial/compile_SegmentPermutation.txt \
  docs/phase2_D2_evidence/initial/initial_verification_run.txt \
  docs/phase2_D2_evidence/initial/phase2_all_constant_statements.txt \
  docs/phase2_D2_evidence/initial/phase2_build.txt \
  docs/phase2_D2_evidence/initial/phase2_declarations.json \
  docs/phase2_D2_evidence/initial/phase2_kernel_axiom_audit.txt \
  docs/phase2_D2_evidence/initial/phase2_theorem_statements.txt \
  docs/phase2_D2_evidence/initial/toolchain_lake.txt \
  docs/phase2_D2_evidence/initial/toolchain_lean.txt \
  docs/phase2_D2_evidence/initial/verification_summary.json \
  docs/phase2_D2_evidence/initial/verified_source_sha256.json \
  docs/phase2_D2_evidence/initial_integrity_check.json \
  docs/phase2_D2_evidence/phase2_all_constant_statements.txt \
  docs/phase2_D2_evidence/phase2_build.txt \
  docs/phase2_D2_evidence/phase2_declarations.json \
  docs/phase2_D2_evidence/phase2_kernel_axiom_audit.txt \
  docs/phase2_D2_evidence/phase2_theorem_statements.txt \
  docs/phase2_D2_evidence/preservation_manifest.json \
  docs/phase2_D2_evidence/toolchain_lake.txt \
  docs/phase2_D2_evidence/toolchain_lean.txt \
  docs/phase2_D2_evidence/verification_run.txt \
  docs/phase2_D2_evidence/verification_summary.json \
  docs/phase2_D2_evidence/verified_source_sha256.json \
  docs/phase2_D2_report.md \
  docs/phase2_D3_evidence/archive_kernel_audit_in_phase2.txt \
  docs/phase2_D3_evidence/archive_theorem_statements_in_phase2.txt \
  docs/phase2_D3_evidence/archived_build.txt \
  docs/phase2_D3_evidence/archived_verify.txt \
  docs/phase2_D3_evidence/baseline_preservation_results.json \
  docs/phase2_D3_evidence/combined_kernel_axiom_audit.txt \
  docs/phase2_D3_evidence/compile_All.txt \
  docs/phase2_D3_evidence/compile_EntryPorts.txt \
  docs/phase2_D3_evidence/compile_IntervalBoundingBox.txt \
  docs/phase2_D3_evidence/compile_IntervalBoundingBoxExamples.txt \
  docs/phase2_D3_evidence/compile_IntervalGeometry.txt \
  docs/phase2_D3_evidence/compile_IntervalSupportReconstruction.txt \
  docs/phase2_D3_evidence/compile_OrbitReconstruction.txt \
  docs/phase2_D3_evidence/compile_OrbitReconstructionExamples.txt \
  docs/phase2_D3_evidence/compile_SegmentPermutation.txt \
  docs/phase2_D3_evidence/d3_all_constant_statements.txt \
  docs/phase2_D3_evidence/d3_declaration_statements.txt \
  docs/phase2_D3_evidence/d3_declarations.json \
  docs/phase2_D3_evidence/d3_kernel_axiom_audit.txt \
  docs/phase2_D3_evidence/d3_theorem_statements.txt \
  docs/phase2_D3_evidence/final_git_status.txt \
  docs/phase2_D3_evidence/final_integrity_check.json \
  docs/phase2_D3_evidence/initial/archive_kernel_audit_in_phase2.txt \
  docs/phase2_D3_evidence/initial/archive_theorem_statements_in_phase2.txt \
  docs/phase2_D3_evidence/initial/archived_build.txt \
  docs/phase2_D3_evidence/initial/archived_verify.txt \
  docs/phase2_D3_evidence/initial/baseline_preservation_results.json \
  docs/phase2_D3_evidence/initial/combined_kernel_axiom_audit.txt \
  docs/phase2_D3_evidence/initial/compile_All.txt \
  docs/phase2_D3_evidence/initial/compile_EntryPorts.txt \
  docs/phase2_D3_evidence/initial/compile_OrbitReconstruction.txt \
  docs/phase2_D3_evidence/initial/compile_OrbitReconstructionExamples.txt \
  docs/phase2_D3_evidence/initial/compile_SegmentPermutation.txt \
  docs/phase2_D3_evidence/initial/d2_all_constant_statements.txt \
  docs/phase2_D3_evidence/initial/d2_declaration_statements.txt \
  docs/phase2_D3_evidence/initial/d2_declarations.json \
  docs/phase2_D3_evidence/initial/d2_kernel_axiom_audit.txt \
  docs/phase2_D3_evidence/initial/d2_theorem_statements.txt \
  docs/phase2_D3_evidence/initial/initial_verification_run.txt \
  docs/phase2_D3_evidence/initial/phase2_all_constant_statements.txt \
  docs/phase2_D3_evidence/initial/phase2_build.txt \
  docs/phase2_D3_evidence/initial/phase2_declarations.json \
  docs/phase2_D3_evidence/initial/phase2_kernel_axiom_audit.txt \
  docs/phase2_D3_evidence/initial/phase2_theorem_statements.txt \
  docs/phase2_D3_evidence/initial/toolchain_lake.txt \
  docs/phase2_D3_evidence/initial/toolchain_lean.txt \
  docs/phase2_D3_evidence/initial/verification_summary.json \
  docs/phase2_D3_evidence/initial/verified_source_sha256.json \
  docs/phase2_D3_evidence/initial_integrity_check.json \
  docs/phase2_D3_evidence/phase2_all_constant_statements.txt \
  docs/phase2_D3_evidence/phase2_build.txt \
  docs/phase2_D3_evidence/phase2_declarations.json \
  docs/phase2_D3_evidence/phase2_kernel_axiom_audit.txt \
  docs/phase2_D3_evidence/phase2_theorem_statements.txt \
  docs/phase2_D3_evidence/preservation_manifest.json \
  docs/phase2_D3_evidence/toolchain_lake.txt \
  docs/phase2_D3_evidence/toolchain_lean.txt \
  docs/phase2_D3_evidence/verification_run.txt \
  docs/phase2_D3_evidence/verification_summary.json \
  docs/phase2_D3_evidence/verified_source_sha256.json \
  docs/phase2_D3_report.md \
  docs/phase2_D4_implementation_plan.md \
  docs/phase2_D4_mathematical_specification.md \
  docs/phase2_D4b_evidence/checkpoint1/ArchiveStatementChecks.lean \
  docs/phase2_D4b_evidence/checkpoint1/ArchiveStatementChecks.txt \
  docs/phase2_D4b_evidence/checkpoint1/Phase2AllConstantChecks.lean \
  docs/phase2_D4b_evidence/checkpoint1/Phase2AllConstantChecks.txt \
  docs/phase2_D4b_evidence/checkpoint1/Phase2StatementChecks.lean \
  docs/phase2_D4b_evidence/checkpoint1/Phase2StatementChecks.txt \
  docs/phase2_D4b_evidence/checkpoint1/archived_build.txt \
  docs/phase2_D4b_evidence/checkpoint1/combined_kernel_audit.txt \
  docs/phase2_D4b_evidence/checkpoint1/compile_All.txt \
  docs/phase2_D4b_evidence/checkpoint1/compile_EntryPorts.txt \
  docs/phase2_D4b_evidence/checkpoint1/compile_IntervalBoundingBox.txt \
  docs/phase2_D4b_evidence/checkpoint1/compile_IntervalBoundingBoxExamples.txt \
  docs/phase2_D4b_evidence/checkpoint1/compile_IntervalGeometry.txt \
  docs/phase2_D4b_evidence/checkpoint1/compile_IntervalSupportReconstruction.txt \
  docs/phase2_D4b_evidence/checkpoint1/compile_LocalSwitch.txt \
  docs/phase2_D4b_evidence/checkpoint1/compile_OrbitReconstruction.txt \
  docs/phase2_D4b_evidence/checkpoint1/compile_OrbitReconstructionExamples.txt \
  docs/phase2_D4b_evidence/checkpoint1/compile_SegmentPermutation.txt \
  docs/phase2_D4b_evidence/checkpoint1/d4b_all_constant_statements.txt \
  docs/phase2_D4b_evidence/checkpoint1/d4b_declarations.json \
  docs/phase2_D4b_evidence/checkpoint1/d4b_kernel_axiom_audit.txt \
  docs/phase2_D4b_evidence/checkpoint1/d4b_theorem_statements.txt \
  docs/phase2_D4b_evidence/checkpoint1/lake_version.txt \
  docs/phase2_D4b_evidence/checkpoint1/lean_version.txt \
  docs/phase2_D4b_evidence/checkpoint1/phase2_build.txt \
  docs/phase2_D4b_evidence/checkpoint1/phase2_declarations.json \
  docs/phase2_D4b_evidence/checkpoint1/verification_summary.json \
  docs/phase2_D4b_evidence/checkpoint1/verified_source_sha256.json \
  docs/phase2_D4b_evidence/checkpoint2/ArchiveStatementChecks.lean \
  docs/phase2_D4b_evidence/checkpoint2/ArchiveStatementChecks.txt \
  docs/phase2_D4b_evidence/checkpoint2/Phase2AllConstantChecks.lean \
  docs/phase2_D4b_evidence/checkpoint2/Phase2AllConstantChecks.txt \
  docs/phase2_D4b_evidence/checkpoint2/Phase2StatementChecks.lean \
  docs/phase2_D4b_evidence/checkpoint2/Phase2StatementChecks.txt \
  docs/phase2_D4b_evidence/checkpoint2/archived_build.txt \
  docs/phase2_D4b_evidence/checkpoint2/combined_kernel_audit.txt \
  docs/phase2_D4b_evidence/checkpoint2/compile_All.txt \
  docs/phase2_D4b_evidence/checkpoint2/compile_CurrentPermutation.txt \
  docs/phase2_D4b_evidence/checkpoint2/compile_EntryPorts.txt \
  docs/phase2_D4b_evidence/checkpoint2/compile_IntervalBoundingBox.txt \
  docs/phase2_D4b_evidence/checkpoint2/compile_IntervalBoundingBoxExamples.txt \
  docs/phase2_D4b_evidence/checkpoint2/compile_IntervalGeometry.txt \
  docs/phase2_D4b_evidence/checkpoint2/compile_IntervalSupportReconstruction.txt \
  docs/phase2_D4b_evidence/checkpoint2/compile_LocalSwitch.txt \
  docs/phase2_D4b_evidence/checkpoint2/compile_LocalSwitchExamples.txt \
  docs/phase2_D4b_evidence/checkpoint2/compile_OrbitReconstruction.txt \
  docs/phase2_D4b_evidence/checkpoint2/compile_OrbitReconstructionExamples.txt \
  docs/phase2_D4b_evidence/checkpoint2/compile_SegmentPermutation.txt \
  docs/phase2_D4b_evidence/checkpoint2/d4b_all_constant_statements.txt \
  docs/phase2_D4b_evidence/checkpoint2/d4b_declarations.json \
  docs/phase2_D4b_evidence/checkpoint2/d4b_kernel_axiom_audit.txt \
  docs/phase2_D4b_evidence/checkpoint2/d4b_theorem_statements.txt \
  docs/phase2_D4b_evidence/checkpoint2/lake_version.txt \
  docs/phase2_D4b_evidence/checkpoint2/lean_version.txt \
  docs/phase2_D4b_evidence/checkpoint2/phase2_build.txt \
  docs/phase2_D4b_evidence/checkpoint2/phase2_declarations.json \
  docs/phase2_D4b_evidence/checkpoint2/verification_summary.json \
  docs/phase2_D4b_evidence/checkpoint2/verified_source_sha256.json \
  docs/phase2_D4b_evidence/checkpoint3/ArchiveStatementChecks.lean \
  docs/phase2_D4b_evidence/checkpoint3/ArchiveStatementChecks.txt \
  docs/phase2_D4b_evidence/checkpoint3/Phase2AllConstantChecks.lean \
  docs/phase2_D4b_evidence/checkpoint3/Phase2AllConstantChecks.txt \
  docs/phase2_D4b_evidence/checkpoint3/Phase2StatementChecks.lean \
  docs/phase2_D4b_evidence/checkpoint3/Phase2StatementChecks.txt \
  docs/phase2_D4b_evidence/checkpoint3/archived_build.txt \
  docs/phase2_D4b_evidence/checkpoint3/combined_kernel_audit.txt \
  docs/phase2_D4b_evidence/checkpoint3/compile_All.txt \
  docs/phase2_D4b_evidence/checkpoint3/compile_CurrentPermutation.txt \
  docs/phase2_D4b_evidence/checkpoint3/compile_EntryPorts.txt \
  docs/phase2_D4b_evidence/checkpoint3/compile_IntervalBoundingBox.txt \
  docs/phase2_D4b_evidence/checkpoint3/compile_IntervalBoundingBoxExamples.txt \
  docs/phase2_D4b_evidence/checkpoint3/compile_IntervalGeometry.txt \
  docs/phase2_D4b_evidence/checkpoint3/compile_IntervalSupportReconstruction.txt \
  docs/phase2_D4b_evidence/checkpoint3/compile_LocalSwitch.txt \
  docs/phase2_D4b_evidence/checkpoint3/compile_LocalSwitchExamples.txt \
  docs/phase2_D4b_evidence/checkpoint3/compile_OrbitReconstruction.txt \
  docs/phase2_D4b_evidence/checkpoint3/compile_OrbitReconstructionExamples.txt \
  docs/phase2_D4b_evidence/checkpoint3/compile_SegmentPermutation.txt \
  docs/phase2_D4b_evidence/checkpoint3/compile_SwitchFactorisation.txt \
  docs/phase2_D4b_evidence/checkpoint3/d4b_all_constant_statements.txt \
  docs/phase2_D4b_evidence/checkpoint3/d4b_declarations.json \
  docs/phase2_D4b_evidence/checkpoint3/d4b_kernel_axiom_audit.txt \
  docs/phase2_D4b_evidence/checkpoint3/d4b_theorem_statements.txt \
  docs/phase2_D4b_evidence/checkpoint3/lake_version.txt \
  docs/phase2_D4b_evidence/checkpoint3/lean_version.txt \
  docs/phase2_D4b_evidence/checkpoint3/phase2_build.txt \
  docs/phase2_D4b_evidence/checkpoint3/phase2_declarations.json \
  docs/phase2_D4b_evidence/checkpoint3/verification_summary.json \
  docs/phase2_D4b_evidence/checkpoint3/verified_source_sha256.json \
  docs/phase2_D4b_evidence/checkpoint4/ArchiveStatementChecks.lean \
  docs/phase2_D4b_evidence/checkpoint4/ArchiveStatementChecks.txt \
  docs/phase2_D4b_evidence/checkpoint4/Phase2AllConstantChecks.lean \
  docs/phase2_D4b_evidence/checkpoint4/Phase2AllConstantChecks.txt \
  docs/phase2_D4b_evidence/checkpoint4/Phase2StatementChecks.lean \
  docs/phase2_D4b_evidence/checkpoint4/Phase2StatementChecks.txt \
  docs/phase2_D4b_evidence/checkpoint4/archived_build.txt \
  docs/phase2_D4b_evidence/checkpoint4/combined_kernel_audit.txt \
  docs/phase2_D4b_evidence/checkpoint4/compile_All.txt \
  docs/phase2_D4b_evidence/checkpoint4/compile_CurrentPermutation.txt \
  docs/phase2_D4b_evidence/checkpoint4/compile_EntryPorts.txt \
  docs/phase2_D4b_evidence/checkpoint4/compile_IntervalBoundingBox.txt \
  docs/phase2_D4b_evidence/checkpoint4/compile_IntervalBoundingBoxExamples.txt \
  docs/phase2_D4b_evidence/checkpoint4/compile_IntervalGeometry.txt \
  docs/phase2_D4b_evidence/checkpoint4/compile_IntervalSupportReconstruction.txt \
  docs/phase2_D4b_evidence/checkpoint4/compile_LocalSwitch.txt \
  docs/phase2_D4b_evidence/checkpoint4/compile_LocalSwitchExamples.txt \
  docs/phase2_D4b_evidence/checkpoint4/compile_OrbitReconstruction.txt \
  docs/phase2_D4b_evidence/checkpoint4/compile_OrbitReconstructionExamples.txt \
  docs/phase2_D4b_evidence/checkpoint4/compile_SegmentPermutation.txt \
  docs/phase2_D4b_evidence/checkpoint4/compile_SwitchCompatibility.txt \
  docs/phase2_D4b_evidence/checkpoint4/compile_SwitchFactorisation.txt \
  docs/phase2_D4b_evidence/checkpoint4/d4b_all_constant_statements.txt \
  docs/phase2_D4b_evidence/checkpoint4/d4b_declarations.json \
  docs/phase2_D4b_evidence/checkpoint4/d4b_kernel_axiom_audit.txt \
  docs/phase2_D4b_evidence/checkpoint4/d4b_theorem_statements.txt \
  docs/phase2_D4b_evidence/checkpoint4/lake_version.txt \
  docs/phase2_D4b_evidence/checkpoint4/lean_version.txt \
  docs/phase2_D4b_evidence/checkpoint4/phase2_build.txt \
  docs/phase2_D4b_evidence/checkpoint4/phase2_declarations.json \
  docs/phase2_D4b_evidence/checkpoint4/verification_summary.json \
  docs/phase2_D4b_evidence/checkpoint4/verified_source_sha256.json \
  docs/phase2_D4b_evidence/final/ArchiveStatementChecks.lean \
  docs/phase2_D4b_evidence/final/ArchiveStatementChecks.txt \
  docs/phase2_D4b_evidence/final/Phase2AllConstantChecks.lean \
  docs/phase2_D4b_evidence/final/Phase2AllConstantChecks.txt \
  docs/phase2_D4b_evidence/final/Phase2StatementChecks.lean \
  docs/phase2_D4b_evidence/final/Phase2StatementChecks.txt \
  docs/phase2_D4b_evidence/final/archive_compile_AffectedPartition.txt \
  docs/phase2_D4b_evidence/final/archive_compile_AlternatingGraph.txt \
  docs/phase2_D4b_evidence/final/archive_compile_Basic.txt \
  docs/phase2_D4b_evidence/final/archive_compile_BoundingBox.txt \
  docs/phase2_D4b_evidence/final/archive_compile_BoundingBoxCounterexamples.txt \
  docs/phase2_D4b_evidence/final/archive_compile_BoundingBoxExamples.txt \
  docs/phase2_D4b_evidence/final/archive_compile_BoundingBoxReconstruction.txt \
  docs/phase2_D4b_evidence/final/archive_compile_ComponentCardinality.txt \
  docs/phase2_D4b_evidence/final/archive_compile_Examples.txt \
  docs/phase2_D4b_evidence/final/archive_compile_ExchangedArcGeometry.txt \
  docs/phase2_D4b_evidence/final/archive_compile_ExchangedCells.txt \
  docs/phase2_D4b_evidence/final/archive_compile_FiniteCardinality.txt \
  docs/phase2_D4b_evidence/final/archive_compile_FiniteCycles.txt \
  docs/phase2_D4b_evidence/final/archive_compile_GeometricExamples.txt \
  docs/phase2_D4b_evidence/final/archive_compile_GeometricSkeleton.txt \
  docs/phase2_D4b_evidence/final/archive_compile_GeometricSupport.txt \
  docs/phase2_D4b_evidence/final/archive_compile_JoinSplitExamples.txt \
  docs/phase2_D4b_evidence/final/archive_compile_JoinSplitIdentity.txt \
  docs/phase2_D4b_evidence/final/archive_compile_Lattice.txt \
  docs/phase2_D4b_evidence/final/archive_compile_LocalSurgery.txt \
  docs/phase2_D4b_evidence/final/archive_compile_Matching.txt \
  docs/phase2_D4b_evidence/final/archive_compile_OrbitCorrespondence.txt \
  docs/phase2_D4b_evidence/final/archive_compile_ReconstructionBijection.txt \
  docs/phase2_D4b_evidence/final/archive_compile_ReconstructionConnectivity.txt \
  docs/phase2_D4b_evidence/final/archive_compile_ReconstructionExamples.txt \
  docs/phase2_D4b_evidence/final/archive_compile_SegmentExtraction.txt \
  docs/phase2_D4b_evidence/final/archive_compile_SegmentGeometry.txt \
  docs/phase2_D4b_evidence/final/archive_compile_SequentialRepairing.txt \
  docs/phase2_D4b_evidence/final/archive_compile_SurgeryComputation.txt \
  docs/phase2_D4b_evidence/final/archive_compile_TilingConnectivity.txt \
  docs/phase2_D4b_evidence/final/archive_compile_TruchetOrientation.txt \
  docs/phase2_D4b_evidence/final/archive_compile_TruchetTiles.txt \
  docs/phase2_D4b_evidence/final/archive_compile_TurmiteLean.txt \
  docs/phase2_D4b_evidence/final/archive_compile_UnaffectedComponents.txt \
  docs/phase2_D4b_evidence/final/archived_build.txt \
  docs/phase2_D4b_evidence/final/archived_kernel_audit.txt \
  docs/phase2_D4b_evidence/final/archived_milestone_preservation.txt \
  docs/phase2_D4b_evidence/final/archived_statement_checks.txt \
  docs/phase2_D4b_evidence/final/combined_kernel_audit.txt \
  docs/phase2_D4b_evidence/final/compile_All.txt \
  docs/phase2_D4b_evidence/final/compile_CurrentPermutation.txt \
  docs/phase2_D4b_evidence/final/compile_EntryPorts.txt \
  docs/phase2_D4b_evidence/final/compile_IntervalBoundingBox.txt \
  docs/phase2_D4b_evidence/final/compile_IntervalBoundingBoxExamples.txt \
  docs/phase2_D4b_evidence/final/compile_IntervalGeometry.txt \
  docs/phase2_D4b_evidence/final/compile_IntervalSupportReconstruction.txt \
  docs/phase2_D4b_evidence/final/compile_LocalSwitch.txt \
  docs/phase2_D4b_evidence/final/compile_LocalSwitchExamples.txt \
  docs/phase2_D4b_evidence/final/compile_OrbitReconstruction.txt \
  docs/phase2_D4b_evidence/final/compile_OrbitReconstructionExamples.txt \
  docs/phase2_D4b_evidence/final/compile_SegmentPermutation.txt \
  docs/phase2_D4b_evidence/final/compile_SwitchCompatibility.txt \
  docs/phase2_D4b_evidence/final/compile_SwitchFactorisation.txt \
  docs/phase2_D4b_evidence/final/d4b_all_constant_statements.txt \
  docs/phase2_D4b_evidence/final/d4b_declarations.json \
  docs/phase2_D4b_evidence/final/d4b_kernel_axiom_audit.txt \
  docs/phase2_D4b_evidence/final/d4b_theorem_statements.txt \
  docs/phase2_D4b_evidence/final/lake_version.txt \
  docs/phase2_D4b_evidence/final/lean_version.txt \
  docs/phase2_D4b_evidence/final/phase2_build.txt \
  docs/phase2_D4b_evidence/final/phase2_declarations.json \
  docs/phase2_D4b_evidence/final/verification_summary.json \
  docs/phase2_D4b_evidence/final/verified_source_sha256.json \
  docs/phase2_D4b_evidence/final_integrity_check.json \
  docs/phase2_D4b_evidence/physical_example_results.json \
  docs/phase2_D4b_evidence/preflight/ArchiveStatementChecks.lean \
  docs/phase2_D4b_evidence/preflight/ArchiveStatementChecks.txt \
  docs/phase2_D4b_evidence/preflight/Phase2AllConstantChecks.lean \
  docs/phase2_D4b_evidence/preflight/Phase2AllConstantChecks.txt \
  docs/phase2_D4b_evidence/preflight/Phase2StatementChecks.lean \
  docs/phase2_D4b_evidence/preflight/Phase2StatementChecks.txt \
  docs/phase2_D4b_evidence/preflight/archive_compile_AffectedPartition.txt \
  docs/phase2_D4b_evidence/preflight/archive_compile_AlternatingGraph.txt \
  docs/phase2_D4b_evidence/preflight/archive_compile_Basic.txt \
  docs/phase2_D4b_evidence/preflight/archive_compile_BoundingBox.txt \
  docs/phase2_D4b_evidence/preflight/archive_compile_BoundingBoxCounterexamples.txt \
  docs/phase2_D4b_evidence/preflight/archive_compile_BoundingBoxExamples.txt \
  docs/phase2_D4b_evidence/preflight/archive_compile_BoundingBoxReconstruction.txt \
  docs/phase2_D4b_evidence/preflight/archive_compile_ComponentCardinality.txt \
  docs/phase2_D4b_evidence/preflight/archive_compile_Examples.txt \
  docs/phase2_D4b_evidence/preflight/archive_compile_ExchangedArcGeometry.txt \
  docs/phase2_D4b_evidence/preflight/archive_compile_ExchangedCells.txt \
  docs/phase2_D4b_evidence/preflight/archive_compile_FiniteCardinality.txt \
  docs/phase2_D4b_evidence/preflight/archive_compile_FiniteCycles.txt \
  docs/phase2_D4b_evidence/preflight/archive_compile_GeometricExamples.txt \
  docs/phase2_D4b_evidence/preflight/archive_compile_GeometricSkeleton.txt \
  docs/phase2_D4b_evidence/preflight/archive_compile_GeometricSupport.txt \
  docs/phase2_D4b_evidence/preflight/archive_compile_JoinSplitExamples.txt \
  docs/phase2_D4b_evidence/preflight/archive_compile_JoinSplitIdentity.txt \
  docs/phase2_D4b_evidence/preflight/archive_compile_Lattice.txt \
  docs/phase2_D4b_evidence/preflight/archive_compile_LocalSurgery.txt \
  docs/phase2_D4b_evidence/preflight/archive_compile_Matching.txt \
  docs/phase2_D4b_evidence/preflight/archive_compile_OrbitCorrespondence.txt \
  docs/phase2_D4b_evidence/preflight/archive_compile_ReconstructionBijection.txt \
  docs/phase2_D4b_evidence/preflight/archive_compile_ReconstructionConnectivity.txt \
  docs/phase2_D4b_evidence/preflight/archive_compile_ReconstructionExamples.txt \
  docs/phase2_D4b_evidence/preflight/archive_compile_SegmentExtraction.txt \
  docs/phase2_D4b_evidence/preflight/archive_compile_SegmentGeometry.txt \
  docs/phase2_D4b_evidence/preflight/archive_compile_SequentialRepairing.txt \
  docs/phase2_D4b_evidence/preflight/archive_compile_SurgeryComputation.txt \
  docs/phase2_D4b_evidence/preflight/archive_compile_TilingConnectivity.txt \
  docs/phase2_D4b_evidence/preflight/archive_compile_TruchetOrientation.txt \
  docs/phase2_D4b_evidence/preflight/archive_compile_TruchetTiles.txt \
  docs/phase2_D4b_evidence/preflight/archive_compile_TurmiteLean.txt \
  docs/phase2_D4b_evidence/preflight/archive_compile_UnaffectedComponents.txt \
  docs/phase2_D4b_evidence/preflight/archived_build.txt \
  docs/phase2_D4b_evidence/preflight/archived_kernel_audit.txt \
  docs/phase2_D4b_evidence/preflight/archived_milestone_preservation.txt \
  docs/phase2_D4b_evidence/preflight/archived_statement_checks.txt \
  docs/phase2_D4b_evidence/preflight/combined_kernel_audit.txt \
  docs/phase2_D4b_evidence/preflight/compile_All.txt \
  docs/phase2_D4b_evidence/preflight/compile_EntryPorts.txt \
  docs/phase2_D4b_evidence/preflight/compile_IntervalBoundingBox.txt \
  docs/phase2_D4b_evidence/preflight/compile_IntervalBoundingBoxExamples.txt \
  docs/phase2_D4b_evidence/preflight/compile_IntervalGeometry.txt \
  docs/phase2_D4b_evidence/preflight/compile_IntervalSupportReconstruction.txt \
  docs/phase2_D4b_evidence/preflight/compile_OrbitReconstruction.txt \
  docs/phase2_D4b_evidence/preflight/compile_OrbitReconstructionExamples.txt \
  docs/phase2_D4b_evidence/preflight/compile_SegmentPermutation.txt \
  docs/phase2_D4b_evidence/preflight/d4b_all_constant_statements.txt \
  docs/phase2_D4b_evidence/preflight/d4b_declarations.json \
  docs/phase2_D4b_evidence/preflight/d4b_kernel_axiom_audit.txt \
  docs/phase2_D4b_evidence/preflight/d4b_theorem_statements.txt \
  docs/phase2_D4b_evidence/preflight/lake_version.txt \
  docs/phase2_D4b_evidence/preflight/lean_version.txt \
  docs/phase2_D4b_evidence/preflight/phase2_build.txt \
  docs/phase2_D4b_evidence/preflight/phase2_declarations.json \
  docs/phase2_D4b_evidence/preflight/verification_summary.json \
  docs/phase2_D4b_evidence/preflight/verified_source_sha256.json \
  docs/phase2_D4b_evidence/preservation_manifest.json \
  docs/phase2_D4b_report.md \
  docs/phase2_archive_preparation_report.md \
  docs/phase2_archive_staging_manifest.md \
  docs/phase2_closure_evidence/archive_payload_manifest.json \
  docs/phase2_closure_evidence/audit_archive.py \
  docs/phase2_closure_evidence/catalogue_declarations.json \
  docs/phase2_closure_evidence/cold_rebuild_precheck.json \
  docs/phase2_closure_evidence/final_state.json \
  docs/phase2_closure_evidence/live/ArchiveStatementChecks.lean \
  docs/phase2_closure_evidence/live/ArchiveStatementChecks.txt \
  docs/phase2_closure_evidence/live/Phase2AllConstantChecks.lean \
  docs/phase2_closure_evidence/live/Phase2AllConstantChecks.txt \
  docs/phase2_closure_evidence/live/Phase2StatementChecks.lean \
  docs/phase2_closure_evidence/live/Phase2StatementChecks.txt \
  docs/phase2_closure_evidence/live/aggregate_build.txt \
  docs/phase2_closure_evidence/live/archived_build.txt \
  docs/phase2_closure_evidence/live/archived_kernel_audit.txt \
  docs/phase2_closure_evidence/live/archived_milestone_preservation.txt \
  docs/phase2_closure_evidence/live/archived_statement_checks.txt \
  docs/phase2_closure_evidence/live/combined_kernel_audit.txt \
  docs/phase2_closure_evidence/live/compile_TurmiteLean.txt \
  docs/phase2_closure_evidence/live/compile_TurmiteLean_AffectedPartition.txt \
  docs/phase2_closure_evidence/live/compile_TurmiteLean_AlternatingGraph.txt \
  docs/phase2_closure_evidence/live/compile_TurmiteLean_Basic.txt \
  docs/phase2_closure_evidence/live/compile_TurmiteLean_BoundingBox.txt \
  docs/phase2_closure_evidence/live/compile_TurmiteLean_BoundingBoxCounterexamples.txt \
  docs/phase2_closure_evidence/live/compile_TurmiteLean_BoundingBoxExamples.txt \
  docs/phase2_closure_evidence/live/compile_TurmiteLean_BoundingBoxReconstruction.txt \
  docs/phase2_closure_evidence/live/compile_TurmiteLean_ComponentCardinality.txt \
  docs/phase2_closure_evidence/live/compile_TurmiteLean_Examples.txt \
  docs/phase2_closure_evidence/live/compile_TurmiteLean_ExchangedArcGeometry.txt \
  docs/phase2_closure_evidence/live/compile_TurmiteLean_ExchangedCells.txt \
  docs/phase2_closure_evidence/live/compile_TurmiteLean_FiniteCardinality.txt \
  docs/phase2_closure_evidence/live/compile_TurmiteLean_FiniteCycles.txt \
  docs/phase2_closure_evidence/live/compile_TurmiteLean_GeometricExamples.txt \
  docs/phase2_closure_evidence/live/compile_TurmiteLean_GeometricSkeleton.txt \
  docs/phase2_closure_evidence/live/compile_TurmiteLean_GeometricSupport.txt \
  docs/phase2_closure_evidence/live/compile_TurmiteLean_JoinSplitExamples.txt \
  docs/phase2_closure_evidence/live/compile_TurmiteLean_JoinSplitIdentity.txt \
  docs/phase2_closure_evidence/live/compile_TurmiteLean_Lattice.txt \
  docs/phase2_closure_evidence/live/compile_TurmiteLean_LocalSurgery.txt \
  docs/phase2_closure_evidence/live/compile_TurmiteLean_Matching.txt \
  docs/phase2_closure_evidence/live/compile_TurmiteLean_OrbitCorrespondence.txt \
  docs/phase2_closure_evidence/live/compile_TurmiteLean_Phase2_All.txt \
  docs/phase2_closure_evidence/live/compile_TurmiteLean_Phase2_CurrentPermutation.txt \
  docs/phase2_closure_evidence/live/compile_TurmiteLean_Phase2_EntryPorts.txt \
  docs/phase2_closure_evidence/live/compile_TurmiteLean_Phase2_IntervalBoundingBox.txt \
  docs/phase2_closure_evidence/live/compile_TurmiteLean_Phase2_IntervalBoundingBoxExamples.txt \
  docs/phase2_closure_evidence/live/compile_TurmiteLean_Phase2_IntervalGeometry.txt \
  docs/phase2_closure_evidence/live/compile_TurmiteLean_Phase2_IntervalSupportReconstruction.txt \
  docs/phase2_closure_evidence/live/compile_TurmiteLean_Phase2_LocalSwitch.txt \
  docs/phase2_closure_evidence/live/compile_TurmiteLean_Phase2_LocalSwitchExamples.txt \
  docs/phase2_closure_evidence/live/compile_TurmiteLean_Phase2_OrbitReconstruction.txt \
  docs/phase2_closure_evidence/live/compile_TurmiteLean_Phase2_OrbitReconstructionExamples.txt \
  docs/phase2_closure_evidence/live/compile_TurmiteLean_Phase2_SegmentPermutation.txt \
  docs/phase2_closure_evidence/live/compile_TurmiteLean_Phase2_SwitchCompatibility.txt \
  docs/phase2_closure_evidence/live/compile_TurmiteLean_Phase2_SwitchFactorisation.txt \
  docs/phase2_closure_evidence/live/compile_TurmiteLean_ReconstructionBijection.txt \
  docs/phase2_closure_evidence/live/compile_TurmiteLean_ReconstructionConnectivity.txt \
  docs/phase2_closure_evidence/live/compile_TurmiteLean_ReconstructionExamples.txt \
  docs/phase2_closure_evidence/live/compile_TurmiteLean_SegmentExtraction.txt \
  docs/phase2_closure_evidence/live/compile_TurmiteLean_SegmentGeometry.txt \
  docs/phase2_closure_evidence/live/compile_TurmiteLean_SequentialRepairing.txt \
  docs/phase2_closure_evidence/live/compile_TurmiteLean_SurgeryComputation.txt \
  docs/phase2_closure_evidence/live/compile_TurmiteLean_TilingConnectivity.txt \
  docs/phase2_closure_evidence/live/compile_TurmiteLean_TruchetOrientation.txt \
  docs/phase2_closure_evidence/live/compile_TurmiteLean_TruchetTiles.txt \
  docs/phase2_closure_evidence/live/compile_TurmiteLean_UnaffectedComponents.txt \
  docs/phase2_closure_evidence/live/lake_version.txt \
  docs/phase2_closure_evidence/live/lean_version.txt \
  docs/phase2_closure_evidence/live/verification_summary.json \
  docs/phase2_closure_evidence/mathematical_claim_register.json \
  docs/phase2_closure_evidence/payload_sync_check.json \
  docs/phase2_closure_evidence/preflight_capture_incident.json \
  docs/phase2_closure_evidence/preflight_manifest.json \
  docs/phase2_closure_evidence/principal_declaration_index.json \
  docs/phase2_closure_evidence/reference_manifest.json \
  docs/phase2_closure_evidence/relocated/ArchiveStatementChecks.lean \
  docs/phase2_closure_evidence/relocated/ArchiveStatementChecks.txt \
  docs/phase2_closure_evidence/relocated/Phase2AllConstantChecks.lean \
  docs/phase2_closure_evidence/relocated/Phase2AllConstantChecks.txt \
  docs/phase2_closure_evidence/relocated/Phase2StatementChecks.lean \
  docs/phase2_closure_evidence/relocated/Phase2StatementChecks.txt \
  docs/phase2_closure_evidence/relocated/aggregate_build.txt \
  docs/phase2_closure_evidence/relocated/archived_build.txt \
  docs/phase2_closure_evidence/relocated/archived_kernel_audit.txt \
  docs/phase2_closure_evidence/relocated/archived_milestone_preservation.txt \
  docs/phase2_closure_evidence/relocated/archived_statement_checks.txt \
  docs/phase2_closure_evidence/relocated/combined_kernel_audit.txt \
  docs/phase2_closure_evidence/relocated/compile_TurmiteLean.txt \
  docs/phase2_closure_evidence/relocated/compile_TurmiteLean_AffectedPartition.txt \
  docs/phase2_closure_evidence/relocated/compile_TurmiteLean_AlternatingGraph.txt \
  docs/phase2_closure_evidence/relocated/compile_TurmiteLean_Basic.txt \
  docs/phase2_closure_evidence/relocated/compile_TurmiteLean_BoundingBox.txt \
  docs/phase2_closure_evidence/relocated/compile_TurmiteLean_BoundingBoxCounterexamples.txt \
  docs/phase2_closure_evidence/relocated/compile_TurmiteLean_BoundingBoxExamples.txt \
  docs/phase2_closure_evidence/relocated/compile_TurmiteLean_BoundingBoxReconstruction.txt \
  docs/phase2_closure_evidence/relocated/compile_TurmiteLean_ComponentCardinality.txt \
  docs/phase2_closure_evidence/relocated/compile_TurmiteLean_Examples.txt \
  docs/phase2_closure_evidence/relocated/compile_TurmiteLean_ExchangedArcGeometry.txt \
  docs/phase2_closure_evidence/relocated/compile_TurmiteLean_ExchangedCells.txt \
  docs/phase2_closure_evidence/relocated/compile_TurmiteLean_FiniteCardinality.txt \
  docs/phase2_closure_evidence/relocated/compile_TurmiteLean_FiniteCycles.txt \
  docs/phase2_closure_evidence/relocated/compile_TurmiteLean_GeometricExamples.txt \
  docs/phase2_closure_evidence/relocated/compile_TurmiteLean_GeometricSkeleton.txt \
  docs/phase2_closure_evidence/relocated/compile_TurmiteLean_GeometricSupport.txt \
  docs/phase2_closure_evidence/relocated/compile_TurmiteLean_JoinSplitExamples.txt \
  docs/phase2_closure_evidence/relocated/compile_TurmiteLean_JoinSplitIdentity.txt \
  docs/phase2_closure_evidence/relocated/compile_TurmiteLean_Lattice.txt \
  docs/phase2_closure_evidence/relocated/compile_TurmiteLean_LocalSurgery.txt \
  docs/phase2_closure_evidence/relocated/compile_TurmiteLean_Matching.txt \
  docs/phase2_closure_evidence/relocated/compile_TurmiteLean_OrbitCorrespondence.txt \
  docs/phase2_closure_evidence/relocated/compile_TurmiteLean_Phase2_All.txt \
  docs/phase2_closure_evidence/relocated/compile_TurmiteLean_Phase2_CurrentPermutation.txt \
  docs/phase2_closure_evidence/relocated/compile_TurmiteLean_Phase2_EntryPorts.txt \
  docs/phase2_closure_evidence/relocated/compile_TurmiteLean_Phase2_IntervalBoundingBox.txt \
  docs/phase2_closure_evidence/relocated/compile_TurmiteLean_Phase2_IntervalBoundingBoxExamples.txt \
  docs/phase2_closure_evidence/relocated/compile_TurmiteLean_Phase2_IntervalGeometry.txt \
  docs/phase2_closure_evidence/relocated/compile_TurmiteLean_Phase2_IntervalSupportReconstruction.txt \
  docs/phase2_closure_evidence/relocated/compile_TurmiteLean_Phase2_LocalSwitch.txt \
  docs/phase2_closure_evidence/relocated/compile_TurmiteLean_Phase2_LocalSwitchExamples.txt \
  docs/phase2_closure_evidence/relocated/compile_TurmiteLean_Phase2_OrbitReconstruction.txt \
  docs/phase2_closure_evidence/relocated/compile_TurmiteLean_Phase2_OrbitReconstructionExamples.txt \
  docs/phase2_closure_evidence/relocated/compile_TurmiteLean_Phase2_SegmentPermutation.txt \
  docs/phase2_closure_evidence/relocated/compile_TurmiteLean_Phase2_SwitchCompatibility.txt \
  docs/phase2_closure_evidence/relocated/compile_TurmiteLean_Phase2_SwitchFactorisation.txt \
  docs/phase2_closure_evidence/relocated/compile_TurmiteLean_ReconstructionBijection.txt \
  docs/phase2_closure_evidence/relocated/compile_TurmiteLean_ReconstructionConnectivity.txt \
  docs/phase2_closure_evidence/relocated/compile_TurmiteLean_ReconstructionExamples.txt \
  docs/phase2_closure_evidence/relocated/compile_TurmiteLean_SegmentExtraction.txt \
  docs/phase2_closure_evidence/relocated/compile_TurmiteLean_SegmentGeometry.txt \
  docs/phase2_closure_evidence/relocated/compile_TurmiteLean_SequentialRepairing.txt \
  docs/phase2_closure_evidence/relocated/compile_TurmiteLean_SurgeryComputation.txt \
  docs/phase2_closure_evidence/relocated/compile_TurmiteLean_TilingConnectivity.txt \
  docs/phase2_closure_evidence/relocated/compile_TurmiteLean_TruchetOrientation.txt \
  docs/phase2_closure_evidence/relocated/compile_TurmiteLean_TruchetTiles.txt \
  docs/phase2_closure_evidence/relocated/compile_TurmiteLean_UnaffectedComponents.txt \
  docs/phase2_closure_evidence/relocated/lake_version.txt \
  docs/phase2_closure_evidence/relocated/lean_version.txt \
  docs/phase2_closure_evidence/relocated/verification_summary.json \
  docs/phase2_closure_evidence/relocated_clean/ArchiveStatementChecks.lean \
  docs/phase2_closure_evidence/relocated_clean/ArchiveStatementChecks.txt \
  docs/phase2_closure_evidence/relocated_clean/Phase2AllConstantChecks.lean \
  docs/phase2_closure_evidence/relocated_clean/Phase2AllConstantChecks.txt \
  docs/phase2_closure_evidence/relocated_clean/Phase2StatementChecks.lean \
  docs/phase2_closure_evidence/relocated_clean/Phase2StatementChecks.txt \
  docs/phase2_closure_evidence/relocated_clean/aggregate_build.txt \
  docs/phase2_closure_evidence/relocated_clean/archived_build.txt \
  docs/phase2_closure_evidence/relocated_clean/archived_kernel_audit.txt \
  docs/phase2_closure_evidence/relocated_clean/archived_milestone_preservation.txt \
  docs/phase2_closure_evidence/relocated_clean/archived_statement_checks.txt \
  docs/phase2_closure_evidence/relocated_clean/combined_kernel_audit.txt \
  docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean.txt \
  docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_AffectedPartition.txt \
  docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_AlternatingGraph.txt \
  docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_Basic.txt \
  docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_BoundingBox.txt \
  docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_BoundingBoxCounterexamples.txt \
  docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_BoundingBoxExamples.txt \
  docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_BoundingBoxReconstruction.txt \
  docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_ComponentCardinality.txt \
  docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_Examples.txt \
  docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_ExchangedArcGeometry.txt \
  docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_ExchangedCells.txt \
  docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_FiniteCardinality.txt \
  docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_FiniteCycles.txt \
  docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_GeometricExamples.txt \
  docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_GeometricSkeleton.txt \
  docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_GeometricSupport.txt \
  docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_JoinSplitExamples.txt \
  docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_JoinSplitIdentity.txt \
  docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_Lattice.txt \
  docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_LocalSurgery.txt \
  docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_Matching.txt \
  docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_OrbitCorrespondence.txt \
  docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_Phase2_All.txt \
  docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_Phase2_CurrentPermutation.txt \
  docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_Phase2_EntryPorts.txt \
  docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_Phase2_IntervalBoundingBox.txt \
  docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_Phase2_IntervalBoundingBoxExamples.txt \
  docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_Phase2_IntervalGeometry.txt \
  docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_Phase2_IntervalSupportReconstruction.txt \
  docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_Phase2_LocalSwitch.txt \
  docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_Phase2_LocalSwitchExamples.txt \
  docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_Phase2_OrbitReconstruction.txt \
  docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_Phase2_OrbitReconstructionExamples.txt \
  docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_Phase2_SegmentPermutation.txt \
  docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_Phase2_SwitchCompatibility.txt \
  docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_Phase2_SwitchFactorisation.txt \
  docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_ReconstructionBijection.txt \
  docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_ReconstructionConnectivity.txt \
  docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_ReconstructionExamples.txt \
  docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_SegmentExtraction.txt \
  docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_SegmentGeometry.txt \
  docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_SequentialRepairing.txt \
  docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_SurgeryComputation.txt \
  docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_TilingConnectivity.txt \
  docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_TruchetOrientation.txt \
  docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_TruchetTiles.txt \
  docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_UnaffectedComponents.txt \
  docs/phase2_closure_evidence/relocated_clean/lake_version.txt \
  docs/phase2_closure_evidence/relocated_clean/lean_version.txt \
  docs/phase2_closure_evidence/relocated_clean/verification_summary.json \
  docs/phase2_closure_evidence/relocation_state.json \
  docs/phase2_closure_evidence/whitespace_precheck.json \
  docs/phase2_closure_manuscript_correspondence.md \
  docs/phase2_closure_reconciliation_issues.md \
  docs/phase2_formal_theorem_catalogue.md \
  docs/phase2_initial_closure_report.md \
  docs/phase2_release_evidence/accepted_phase2_D4b_report.md.base64 \
  docs/phase2_release_evidence/accepted_phase2_archive_preparation_report.md.base64 \
  docs/phase2_release_evidence/accepted_phase2_archive_staging_manifest.md.base64 \
  docs/phase2_release_evidence/audit_archive_before_release.py \
  docs/phase2_release_evidence/before_release_archive_payload_manifest.json \
  docs/phase2_release_evidence/before_release_final_state.json \
  docs/phase2_release_evidence/before_release_payload_sync_check.json \
  docs/phase2_release_evidence/commit_message.txt \
  docs/phase2_release_evidence/final_whitespace_check.json \
  docs/phase2_release_evidence/initial_release_integrity_check.json \
  docs/phase2_release_evidence/live/ArchiveStatementChecks.lean \
  docs/phase2_release_evidence/live/ArchiveStatementChecks.txt \
  docs/phase2_release_evidence/live/Phase2AllConstantChecks.lean \
  docs/phase2_release_evidence/live/Phase2AllConstantChecks.txt \
  docs/phase2_release_evidence/live/Phase2StatementChecks.lean \
  docs/phase2_release_evidence/live/Phase2StatementChecks.txt \
  docs/phase2_release_evidence/live/aggregate_build.txt \
  docs/phase2_release_evidence/live/archived_build.txt \
  docs/phase2_release_evidence/live/archived_kernel_audit.txt \
  docs/phase2_release_evidence/live/archived_milestone_preservation.txt \
  docs/phase2_release_evidence/live/archived_statement_checks.txt \
  docs/phase2_release_evidence/live/combined_kernel_audit.txt \
  docs/phase2_release_evidence/live/compile_TurmiteLean.txt \
  docs/phase2_release_evidence/live/compile_TurmiteLean_AffectedPartition.txt \
  docs/phase2_release_evidence/live/compile_TurmiteLean_AlternatingGraph.txt \
  docs/phase2_release_evidence/live/compile_TurmiteLean_Basic.txt \
  docs/phase2_release_evidence/live/compile_TurmiteLean_BoundingBox.txt \
  docs/phase2_release_evidence/live/compile_TurmiteLean_BoundingBoxCounterexamples.txt \
  docs/phase2_release_evidence/live/compile_TurmiteLean_BoundingBoxExamples.txt \
  docs/phase2_release_evidence/live/compile_TurmiteLean_BoundingBoxReconstruction.txt \
  docs/phase2_release_evidence/live/compile_TurmiteLean_ComponentCardinality.txt \
  docs/phase2_release_evidence/live/compile_TurmiteLean_Examples.txt \
  docs/phase2_release_evidence/live/compile_TurmiteLean_ExchangedArcGeometry.txt \
  docs/phase2_release_evidence/live/compile_TurmiteLean_ExchangedCells.txt \
  docs/phase2_release_evidence/live/compile_TurmiteLean_FiniteCardinality.txt \
  docs/phase2_release_evidence/live/compile_TurmiteLean_FiniteCycles.txt \
  docs/phase2_release_evidence/live/compile_TurmiteLean_GeometricExamples.txt \
  docs/phase2_release_evidence/live/compile_TurmiteLean_GeometricSkeleton.txt \
  docs/phase2_release_evidence/live/compile_TurmiteLean_GeometricSupport.txt \
  docs/phase2_release_evidence/live/compile_TurmiteLean_JoinSplitExamples.txt \
  docs/phase2_release_evidence/live/compile_TurmiteLean_JoinSplitIdentity.txt \
  docs/phase2_release_evidence/live/compile_TurmiteLean_Lattice.txt \
  docs/phase2_release_evidence/live/compile_TurmiteLean_LocalSurgery.txt \
  docs/phase2_release_evidence/live/compile_TurmiteLean_Matching.txt \
  docs/phase2_release_evidence/live/compile_TurmiteLean_OrbitCorrespondence.txt \
  docs/phase2_release_evidence/live/compile_TurmiteLean_Phase2_All.txt \
  docs/phase2_release_evidence/live/compile_TurmiteLean_Phase2_CurrentPermutation.txt \
  docs/phase2_release_evidence/live/compile_TurmiteLean_Phase2_EntryPorts.txt \
  docs/phase2_release_evidence/live/compile_TurmiteLean_Phase2_IntervalBoundingBox.txt \
  docs/phase2_release_evidence/live/compile_TurmiteLean_Phase2_IntervalBoundingBoxExamples.txt \
  docs/phase2_release_evidence/live/compile_TurmiteLean_Phase2_IntervalGeometry.txt \
  docs/phase2_release_evidence/live/compile_TurmiteLean_Phase2_IntervalSupportReconstruction.txt \
  docs/phase2_release_evidence/live/compile_TurmiteLean_Phase2_LocalSwitch.txt \
  docs/phase2_release_evidence/live/compile_TurmiteLean_Phase2_LocalSwitchExamples.txt \
  docs/phase2_release_evidence/live/compile_TurmiteLean_Phase2_OrbitReconstruction.txt \
  docs/phase2_release_evidence/live/compile_TurmiteLean_Phase2_OrbitReconstructionExamples.txt \
  docs/phase2_release_evidence/live/compile_TurmiteLean_Phase2_SegmentPermutation.txt \
  docs/phase2_release_evidence/live/compile_TurmiteLean_Phase2_SwitchCompatibility.txt \
  docs/phase2_release_evidence/live/compile_TurmiteLean_Phase2_SwitchFactorisation.txt \
  docs/phase2_release_evidence/live/compile_TurmiteLean_ReconstructionBijection.txt \
  docs/phase2_release_evidence/live/compile_TurmiteLean_ReconstructionConnectivity.txt \
  docs/phase2_release_evidence/live/compile_TurmiteLean_ReconstructionExamples.txt \
  docs/phase2_release_evidence/live/compile_TurmiteLean_SegmentExtraction.txt \
  docs/phase2_release_evidence/live/compile_TurmiteLean_SegmentGeometry.txt \
  docs/phase2_release_evidence/live/compile_TurmiteLean_SequentialRepairing.txt \
  docs/phase2_release_evidence/live/compile_TurmiteLean_SurgeryComputation.txt \
  docs/phase2_release_evidence/live/compile_TurmiteLean_TilingConnectivity.txt \
  docs/phase2_release_evidence/live/compile_TurmiteLean_TruchetOrientation.txt \
  docs/phase2_release_evidence/live/compile_TurmiteLean_TruchetTiles.txt \
  docs/phase2_release_evidence/live/compile_TurmiteLean_UnaffectedComponents.txt \
  docs/phase2_release_evidence/live/lake_version.txt \
  docs/phase2_release_evidence/live/lean_version.txt \
  docs/phase2_release_evidence/live/verification_summary.json \
  docs/phase2_release_evidence/pre_release_manifest.json \
  docs/phase2_release_evidence/release_preservation_exception.json \
  docs/phase2_release_evidence/relocated_clean/ArchiveStatementChecks.lean \
  docs/phase2_release_evidence/relocated_clean/ArchiveStatementChecks.txt \
  docs/phase2_release_evidence/relocated_clean/Phase2AllConstantChecks.lean \
  docs/phase2_release_evidence/relocated_clean/Phase2AllConstantChecks.txt \
  docs/phase2_release_evidence/relocated_clean/Phase2StatementChecks.lean \
  docs/phase2_release_evidence/relocated_clean/Phase2StatementChecks.txt \
  docs/phase2_release_evidence/relocated_clean/aggregate_build.txt \
  docs/phase2_release_evidence/relocated_clean/archived_build.txt \
  docs/phase2_release_evidence/relocated_clean/archived_kernel_audit.txt \
  docs/phase2_release_evidence/relocated_clean/archived_milestone_preservation.txt \
  docs/phase2_release_evidence/relocated_clean/archived_statement_checks.txt \
  docs/phase2_release_evidence/relocated_clean/combined_kernel_audit.txt \
  docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean.txt \
  docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_AffectedPartition.txt \
  docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_AlternatingGraph.txt \
  docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_Basic.txt \
  docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_BoundingBox.txt \
  docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_BoundingBoxCounterexamples.txt \
  docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_BoundingBoxExamples.txt \
  docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_BoundingBoxReconstruction.txt \
  docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_ComponentCardinality.txt \
  docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_Examples.txt \
  docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_ExchangedArcGeometry.txt \
  docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_ExchangedCells.txt \
  docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_FiniteCardinality.txt \
  docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_FiniteCycles.txt \
  docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_GeometricExamples.txt \
  docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_GeometricSkeleton.txt \
  docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_GeometricSupport.txt \
  docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_JoinSplitExamples.txt \
  docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_JoinSplitIdentity.txt \
  docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_Lattice.txt \
  docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_LocalSurgery.txt \
  docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_Matching.txt \
  docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_OrbitCorrespondence.txt \
  docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_Phase2_All.txt \
  docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_Phase2_CurrentPermutation.txt \
  docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_Phase2_EntryPorts.txt \
  docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_Phase2_IntervalBoundingBox.txt \
  docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_Phase2_IntervalBoundingBoxExamples.txt \
  docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_Phase2_IntervalGeometry.txt \
  docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_Phase2_IntervalSupportReconstruction.txt \
  docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_Phase2_LocalSwitch.txt \
  docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_Phase2_LocalSwitchExamples.txt \
  docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_Phase2_OrbitReconstruction.txt \
  docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_Phase2_OrbitReconstructionExamples.txt \
  docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_Phase2_SegmentPermutation.txt \
  docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_Phase2_SwitchCompatibility.txt \
  docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_Phase2_SwitchFactorisation.txt \
  docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_ReconstructionBijection.txt \
  docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_ReconstructionConnectivity.txt \
  docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_ReconstructionExamples.txt \
  docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_SegmentExtraction.txt \
  docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_SegmentGeometry.txt \
  docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_SequentialRepairing.txt \
  docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_SurgeryComputation.txt \
  docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_TilingConnectivity.txt \
  docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_TruchetOrientation.txt \
  docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_TruchetTiles.txt \
  docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_UnaffectedComponents.txt \
  docs/phase2_release_evidence/relocated_clean/lake_version.txt \
  docs/phase2_release_evidence/relocated_clean/lean_version.txt \
  docs/phase2_release_evidence/relocated_clean/verification_summary.json \
  docs/phase2_release_evidence/relocation_cleanup.json \
  docs/phase2_release_evidence/relocation_precheck.json \
  docs/phase2_release_evidence/stage1_completion.json \
  docs/phase2_release_evidence/stage1_preservation_check.json \
  docs/phase2_release_evidence/tag_message.txt \
  docs/phase2_release_evidence/verify_archive_payload.py \
  docs/phase2_release_evidence/whitespace_classifier_incident.json \
  docs/phase2_release_integrity_note.md \
  scripts/phase2/KernelAudit.lean \
  scripts/verify_phase2.py \
  scripts/verify_phase2.sh \
  scripts/verify_phase2_D4b.py
```

## Independent staged and committed verification

Capture the detached machine index SHA-256 independently. Require exact equality of staged names to its explicit addition list, exact equality of the full staged tree to its path set, all staged blob hashes, and all 106 inherited blobs to their A–C2 versions. Run `git diff --cached --check` and inspect the staged summary before committing. Any unexpected whitespace or integrity discrepancy stops the procedure; no further correction is authorised.

```sh
python3 docs/phase2_release_evidence/verify_archive_payload.py --mode working --expected-index-sha256 "$RELEASE_INDEX_SHA256"
python3 docs/phase2_release_evidence/verify_archive_payload.py --mode staged --expected-index-sha256 "$RELEASE_INDEX_SHA256"
git diff --cached --check
git diff --cached --stat
git commit -F docs/phase2_release_evidence/commit_message.txt
git tag -a truchet-lean-v2.0-D1-D4b -F docs/phase2_release_evidence/tag_message.txt HEAD
python3 docs/phase2_release_evidence/verify_archive_payload.py --mode committed --expected-index-sha256 "$RELEASE_INDEX_SHA256"
```

After creation, verify the tag object is annotated and its peeled target equals the new commit; rebuild and run the full portable audit from that exact committed snapshot. Confirm no tracked or untracked Git changes remain and the v1 tag object/target are unchanged. Post-commit results are saved outside the committed payload to avoid changing the snapshot being verified. No push is performed.

See [the preparation report](phase2_archive_preparation_report.md) for exact messages, prerequisites, scope and cache-free audit provenance. The initial closure blocker and old 619-path proposal remain available as reversible pre-release records rather than silently overwritten history.
