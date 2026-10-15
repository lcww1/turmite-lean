# Phase III archival staging manifest — proposal only

**BLOCKED — final protected-reference preservation failed.** `vant-hunts/MECHANISM.md` changed during this closure run: approved SHA-256 `7c91471e6e0b2bcb9a0f9e2697bdde2bbf5cd9e4e346639ccc294f9845b0ae7c`, observed SHA-256 `f966129c1bcb4917a576b0a7b148a74f314c392830057fc2f1e5617b3e4d2995`. Its original 17,975-line prefix remains byte-identical to the approved file; 75 lines were appended (18,050 total), with observed modification time 2026-10-15 21:23:04 UTC. The agent did not write that tree. The other five designated reference hashes, all 3,404 accepted project files, HEAD, index and old tags remain unchanged. Fresh mathematical audits passed, but archival preparation must stop pending human reconciliation of the new whole-file reference version. The new hash is not adopted as an approved baseline. No staging, commit, tag or push is authorised or performed.

**BLOCKED CANDIDATE ALLOWLIST — NOT COMMIT-READY AND NOT AUTHORISATION TO STAGE.** This allowlist proposes 3,411 exact files: 871 unchanged tracked files plus 2,540 additions, with no tracked modifications/deletions. The additions are 2,533 accepted untracked files and seven new closure reports. All paths are relative to `/Users/liamwelsh/Claude/turmite-lean/`. The two historically authorised aggregate/wrapper updates are already in the accepted untracked baseline; this closure changes neither again.

Baseline branch `phase3-D5-attachments-spec`, HEAD `e6121550c13ce1729e5210407831416f4d57f4ba`, index SHA-256 `918a95c439d0e2650fc2b35b415ebb3640f9e77226b528af5b05327eaabe58d4`. The v1/v2 annotated tags must remain unchanged. Proposed v3 tag: `truchet-lean-v3.0-D5a-D5b5b`, absent at preparation. No Git mutation has been executed.

## Selection and digest convention

All 3,404 accepted files are retained, including duplicate historical outputs, source snapshots and failed audit diagnostics. Only the seven required closure Markdown files are new. Exclude `.lake`, build caches, ignored calculations/cold copies, Finder metadata, Git internals and protected reference trees. No source or historical evidence is edited to obtain whitespace compliance.

The table below is the full path allowlist. It gives numeric SHA-256 for every file except this manifest itself. `EXTERNAL` is the **single explicit self-digest exclusion**: the manifest's final numeric SHA-256 and the complete 3,411-file hash mapping are measured in `.lake/phase3_closure/20261015T211756Z/final_preparation_integrity.json` and its digest is supplied externally in the completion response. A file cannot contain its own cryptographic digest without circularity; no recursive self-hash or other omitted digest is claimed. The other six new documents are finalized before this table and their exact hashes are included. The final BLOCKED observer record computes this file's digest too; no passing release seal is issued.

The accepted-addition whitespace precheck passed; the final document-only whitespace check is reported with the blocker. The reference-preservation gate has failed, so this is not a release seal. Normal no-index difference exit 1 without diagnostics is accepted. A diagnostic is a blocker, not a reason to trim a frozen file. Exact mathematical and cache-free checks are in the verification log; historical reports remain historical.

## Full proposed tree

| Path | Status relative to HEAD | Bytes | SHA-256 | Provenance |
|---|---|---:|---|---|
| `.github/workflows/lean_action_ci.yml` | tracked unchanged | 200 | `ee2346831f3d27d3c532e86b153c306b28d019f5b4cd9f0b863eb0ba57799fc6` | v2 archived blob |
| `.gitignore` | tracked unchanged | 42 | `5c9903409bf71b5515edec02238f10dc9a81708e369e96eda08bfec70a92bee1` | v2 archived blob |
| `AGENTS.md` | tracked unchanged | 3284 | `7e632be6082a26a60499bdb08c1463c2be3dfb64d0305646143b971ba3d74d66` | v2 archived blob |
| `README.md` | tracked unchanged | 5279 | `b219c2e170d857a7416737a80eb8868d64c96c2d685e2e62c603029c71074e8a` | v2 archived blob |
| `TurmiteLean.lean` | tracked unchanged | 1218 | `d7073d4c74149898066f5d0c3e4432fabe51c9be078abf6dec8f201a2e09fde8` | v2 archived blob |
| `TurmiteLean/AffectedPartition.lean` | tracked unchanged | 6066 | `2423817e9dc0646df0bdfc750bf0565147bc901224ca91a6558b4c70c368f99f` | v2 archived blob |
| `TurmiteLean/AlternatingGraph.lean` | tracked unchanged | 3682 | `6248e579323c6a90ae9f32ddde668b5c5d70b9ff1d2c891c682422ed249b719e` | v2 archived blob |
| `TurmiteLean/Basic.lean` | tracked unchanged | 21 | `a88fef4d3efa63c9f9f5c948dd5ba1de3ea09d828ce8388ee83fa3d039e734a4` | v2 archived blob |
| `TurmiteLean/BoundingBox.lean` | tracked unchanged | 8165 | `e6aac872b7293249341c09e45358f8355bb02934ffed25bda4173fc24e18d955` | v2 archived blob |
| `TurmiteLean/BoundingBoxCounterexamples.lean` | tracked unchanged | 7362 | `1506666aab9794d6d87803235c4244bffb91e0469c72d39745f20ee6907c7a27` | v2 archived blob |
| `TurmiteLean/BoundingBoxExamples.lean` | tracked unchanged | 10798 | `f6d152a0f51916fcca60c5044a3487fb3094b156efe5b3a8dd30981bc6435fe7` | v2 archived blob |
| `TurmiteLean/BoundingBoxReconstruction.lean` | tracked unchanged | 12554 | `e12df0f699f82b46db594d2a93bb6b1f98da06e5ead33725dc684314ab624730` | v2 archived blob |
| `TurmiteLean/ComponentCardinality.lean` | tracked unchanged | 4850 | `697cf79b9e6490741fe3caa330872365701a0ee38b8223aab87a786dab3a2cbf` | v2 archived blob |
| `TurmiteLean/Examples.lean` | tracked unchanged | 9753 | `3729004fb80926065b9d3708a10f58b8492c06a4540ba6a986a0c4574dae6dbc` | v2 archived blob |
| `TurmiteLean/ExchangedArcGeometry.lean` | tracked unchanged | 6371 | `eadbdfa5b0c32a709606ea346f34c105ea00cc3d41cb7a551fc1615826a533f9` | v2 archived blob |
| `TurmiteLean/ExchangedCells.lean` | tracked unchanged | 3627 | `4b485ba3e78943e99c51bc8d0ab2a6f0fcc37f73afe13fdbcf93472958c20ec6` | v2 archived blob |
| `TurmiteLean/FiniteCardinality.lean` | tracked unchanged | 7052 | `b3b53d2ce0ebd75800a95a5dba56fed05415003ee3f0595fef8f005681fbbf97` | v2 archived blob |
| `TurmiteLean/FiniteCycles.lean` | tracked unchanged | 9120 | `dffe78285449f4d7c642337fccfac05d17e7d348c82bb28853054d9ef6016a13` | v2 archived blob |
| `TurmiteLean/GeometricExamples.lean` | tracked unchanged | 10154 | `2459bd0dcdd38e9c7a0493bd97c1d3b05856175dcde346a1144866c199a912d2` | v2 archived blob |
| `TurmiteLean/GeometricSkeleton.lean` | tracked unchanged | 5714 | `120582a3c3e2d741de0546075078cbb54ebaa2df60ab4f4eb8c525123daafd4a` | v2 archived blob |
| `TurmiteLean/GeometricSupport.lean` | tracked unchanged | 8648 | `5bc96929ffb9e46cdc10fec45c82086861130e165eb6de347b09aeca3ca6fd6d` | v2 archived blob |
| `TurmiteLean/JoinSplitExamples.lean` | tracked unchanged | 17877 | `22665146e519a991e0d6af886959c871efc2acf027ac94640129acd149bd080f` | v2 archived blob |
| `TurmiteLean/JoinSplitIdentity.lean` | tracked unchanged | 9102 | `0920e924566606cde02705224661a1c89f5c7f7ad81ebcdb97dc488a339afc9a` | v2 archived blob |
| `TurmiteLean/Lattice.lean` | tracked unchanged | 2293 | `23c4ba2a5c1aad6817b66cba3fe02c484a2ca614142f6e58dace46772ab673a6` | v2 archived blob |
| `TurmiteLean/LocalSurgery.lean` | tracked unchanged | 10884 | `4603c33d50dfee19e8816ca6f333cb17c437c0bac7c996478d435710f8e7fe88` | v2 archived blob |
| `TurmiteLean/Matching.lean` | tracked unchanged | 2905 | `7f0ec2da051136e3f2d34b4a8ebda1ac10d9e6912f07ca9d658ba8a77df7fb0b` | v2 archived blob |
| `TurmiteLean/OrbitCorrespondence.lean` | tracked unchanged | 14094 | `f664362d462859a245e27a2d8b01375dc8f54732f84c5d753b25e4bcbb04eb2f` | v2 archived blob |
| `TurmiteLean/Phase2/All.lean` | tracked unchanged | 621 | `bb5674f58e87ab5bd1882d347e636a92844f35ad89ae3f39b22c79953473fba3` | v2 archived blob |
| `TurmiteLean/Phase2/CurrentPermutation.lean` | tracked unchanged | 17169 | `8576ed008d22ebb90b6c850a7c8e86184deca082cd5f418d711b46d29682f939` | v2 archived blob |
| `TurmiteLean/Phase2/EntryPorts.lean` | tracked unchanged | 12332 | `9c95e09f1b52746143833d8a59c40a9c67e8068b8cb416cbfc73a340567ec2d8` | v2 archived blob |
| `TurmiteLean/Phase2/IntervalBoundingBox.lean` | tracked unchanged | 7706 | `c998c8695766a1d6ad443f1e40ec42bb58da149ce176689bfd8ea1dee34ba29f` | v2 archived blob |
| `TurmiteLean/Phase2/IntervalBoundingBoxExamples.lean` | tracked unchanged | 15209 | `fc068b77c703e3cda24a28a1e453b4f3c7a384e47c39a3cf5369cc45b16c470c` | v2 archived blob |
| `TurmiteLean/Phase2/IntervalGeometry.lean` | tracked unchanged | 4506 | `24c8ac410dc30ef2548fffd3edc4692d5b468c26e16ad94841428000cb0b6654` | v2 archived blob |
| `TurmiteLean/Phase2/IntervalSupportReconstruction.lean` | tracked unchanged | 7320 | `c6893debaa1754f8935e35f58f606e8a42d653e279ef32e51cb99bf1baf717e9` | v2 archived blob |
| `TurmiteLean/Phase2/LocalSwitch.lean` | tracked unchanged | 11032 | `3f051550883d4b596f7aeed900e7b1077286178f3439c3e23199782d0f2ff8f2` | v2 archived blob |
| `TurmiteLean/Phase2/LocalSwitchExamples.lean` | tracked unchanged | 27584 | `2bcf8844f942c5251932506e1e9a57036e7630ed9f7c3f2ddb42586a6a2ac84a` | v2 archived blob |
| `TurmiteLean/Phase2/OrbitReconstruction.lean` | tracked unchanged | 11225 | `b2fb1e93ac6e9eeac3d93dcc02aa9f00c918b7a4d9acec082576583a8a0be822` | v2 archived blob |
| `TurmiteLean/Phase2/OrbitReconstructionExamples.lean` | tracked unchanged | 7717 | `8a4dc01524a78839e4eb486a83ecf89ad0d9127ecb744db0ca49d3342ccc034b` | v2 archived blob |
| `TurmiteLean/Phase2/SegmentPermutation.lean` | tracked unchanged | 16339 | `e51d748e26efc21a6b2c7283a63695dc6f598799ef4c0a2d3b8a5fbdf5617256` | v2 archived blob |
| `TurmiteLean/Phase2/SwitchCompatibility.lean` | tracked unchanged | 22202 | `d8def2303c0d0437389a530367fae7c47ab8d7b76d4cfed91a477d2711fa7f77` | v2 archived blob |
| `TurmiteLean/Phase2/SwitchFactorisation.lean` | tracked unchanged | 11494 | `1b567ca09c2bd418c52aa44ed6114cfa586c6ce1d5a5ec14136c27d48f472331` | v2 archived blob |
| `TurmiteLean/Phase3/All.lean` | addition | 1290 | `dd9c11dcefadbba721e75f52fa6f46601f60579b7906f39ffd432b8c2c5b084b` | accepted Phase III payload / historical evidence |
| `TurmiteLean/Phase3/CompanionHypergraph.lean` | addition | 55593 | `f42ef812bcdcec9879cfb192fb681a6e630de83447b6b0afc80c093dbbcad60d` | accepted Phase III payload / historical evidence |
| `TurmiteLean/Phase3/CompanionIncidence.lean` | addition | 14828 | `4cf0dad3a8c892532db928f13da9bd0d4744b6e60c688d9b69ea9f6748643e7c` | accepted Phase III payload / historical evidence |
| `TurmiteLean/Phase3/GammaFlankingBounds.lean` | addition | 4291 | `fe6755dcd435bf010ba7481918fef05fadbf7d144f2fda05f4e3cca5b40277a9` | accepted Phase III payload / historical evidence |
| `TurmiteLean/Phase3/GammaFlankingExamples.lean` | addition | 5802 | `52dabf89ce3d5e311918de087913de292a0d448c9a27a753805fa7335a5b3990` | accepted Phase III payload / historical evidence |
| `TurmiteLean/Phase3/GammaGrowthBinExamples.lean` | addition | 13000 | `4be58b607f7aa2d8d1c51ae02f148dfff3e4f4d667747fba12a14540ea0c1d51` | accepted Phase III payload / historical evidence |
| `TurmiteLean/Phase3/GammaGrowthBins.lean` | addition | 9842 | `6540001b5e0aebca96e2ef67f551fe8789e35563729eff7939c479ccd1f702e4` | accepted Phase III payload / historical evidence |
| `TurmiteLean/Phase3/GammaPhysicalExamples.lean` | addition | 34336 | `4ee1f6b165be2c38d2ea0e42f6c525601734ee2e5bf62aaa8f6baa998d4f6844` | accepted Phase III payload / historical evidence |
| `TurmiteLean/Phase3/GammaPieces.lean` | addition | 23972 | `8c45ffbcf577ed54aaaf4d6b6d44af53e02b309a74252efe62ed64cca6999f45` | accepted Phase III payload / historical evidence |
| `TurmiteLean/Phase3/GammaReturn.lean` | addition | 13096 | `f3df349da9879c28f5daf2fdd77319633137f1bb3800e56383f736779cf28943` | accepted Phase III payload / historical evidence |
| `TurmiteLean/Phase3/GammaReturnBoundingBox.lean` | addition | 9970 | `a6068e4105768e93c89db4dad0b10b89af011251579279852e9b4b2632abc158` | accepted Phase III payload / historical evidence |
| `TurmiteLean/Phase3/GammaReturnBoxExamples.lean` | addition | 6591 | `3de2a010c1651474a8e86bd99fd047365d0eeded102af660f390f990548e18a2` | accepted Phase III payload / historical evidence |
| `TurmiteLean/Phase3/GammaReturnExamples.lean` | addition | 15701 | `1e7f02e00fea9c05a265e765046b1d3a7a82b7f80fa277b5534cabbfd121b7e0` | accepted Phase III payload / historical evidence |
| `TurmiteLean/Phase3/GammaReturnFactorisation.lean` | addition | 4513 | `0d7181ec3f9f14c1186abecbe5b391300f2ff53bffb82a52c836c074e74f8974` | accepted Phase III payload / historical evidence |
| `TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean` | addition | 15251 | `fa7d7ed9ea4e4db984a98b97c0d852e463ea94319fc4788a43e07b174fdfa59a` | accepted Phase III payload / historical evidence |
| `TurmiteLean/Phase3/GammaReturnOrbitExamples.lean` | addition | 8016 | `bd8c3eae70cb59c567ba31646404db68f9ec383c56bfb3f7b39c6a0a4e1e12af` | accepted Phase III payload / historical evidence |
| `TurmiteLean/Phase3/GammaReturnOrbits.lean` | addition | 13606 | `4cafb21a0575fccd04b67e521e8a0bde35c10df3aad62a11d1d60a786c91885a` | accepted Phase III payload / historical evidence |
| `TurmiteLean/Phase3/GammaReturnSupport.lean` | addition | 17307 | `74407554fe88e1afa650c13043ca3bcd18c4a2fab0afbe8cd00b95a5a0d4ad75` | accepted Phase III payload / historical evidence |
| `TurmiteLean/Phase3/GammaReturnSupportExamples.lean` | addition | 6703 | `084d799ce771f7b831fdd338bdcbd5220d45eabbe7c101af84bddf79b4a26013` | accepted Phase III payload / historical evidence |
| `TurmiteLean/Phase3/GammaSlotExamples.lean` | addition | 7360 | `eb964589fc0002558770db1783f946e784f7f2d0bb8c07e32cfe70c78e722146` | accepted Phase III payload / historical evidence |
| `TurmiteLean/Phase3/GammaSlots.lean` | addition | 22006 | `cc8bb63f033f53cd3f5b70788e4f4cb58f3e4ce0dde68954b29a5531be1191ef` | accepted Phase III payload / historical evidence |
| `TurmiteLean/Phase3/GammaStar.lean` | addition | 9092 | `ac3e92c7b92583b0d016f3c6f48198047df4ecd9fb862ff2b6f156f2c3fdb17a` | accepted Phase III payload / historical evidence |
| `TurmiteLean/Phase3/GammaStarExamples.lean` | addition | 31721 | `9f38cd7158f0ef1651cb92c4c53395cc3963dedd24cc9f971c438d1acbf846b9` | accepted Phase III payload / historical evidence |
| `TurmiteLean/Phase3/InteractionBlocks.lean` | addition | 26187 | `18c3941d2f899c71b47721b7f92eca46354ff2f59528ee255fde489b20cf9a9b` | accepted Phase III payload / historical evidence |
| `TurmiteLean/Phase3/InteractionBlocksExamples.lean` | addition | 27683 | `4411178c5fa15b9499728f041c7c7a50a3be41a67790b4a7ba5f8d05913eac12` | accepted Phase III payload / historical evidence |
| `TurmiteLean/Phase3/LocalIncidence.lean` | addition | 12950 | `4e00fe3e262cd0db1d9118c680970a6a2952ae4d94881fbd30ebd1cf860e7037` | accepted Phase III payload / historical evidence |
| `TurmiteLean/Phase3/LocalIncidenceExamples.lean` | addition | 11128 | `775b691b7f75d4e43fb4c8f4980d68124389605356c38f8f03be93a18bcb437b` | accepted Phase III payload / historical evidence |
| `TurmiteLean/Phase3/RoutingHypergraph.lean` | addition | 14232 | `92d26e04efe7b2e53a59a51b23cfa895385946dbfd0771ee90633e4b2bf1c305` | accepted Phase III payload / historical evidence |
| `TurmiteLean/Phase3/RoutingHypergraphExamples.lean` | addition | 10351 | `b7e88f4fc0e3c4b6d37c6c9b7a922e8a7e77f45357b28aa2f79fa6c1050232ee` | accepted Phase III payload / historical evidence |
| `TurmiteLean/ReconstructionBijection.lean` | tracked unchanged | 4179 | `196f35e045207d9f559fad9c97c8cf91a3f26bfdf68a5b68ca19d3d23ce14e3f` | v2 archived blob |
| `TurmiteLean/ReconstructionConnectivity.lean` | tracked unchanged | 4589 | `167242a9d24f9f4516efde1424f45bacec2c952c41fc6681744211c36fc356fa` | v2 archived blob |
| `TurmiteLean/ReconstructionExamples.lean` | tracked unchanged | 12878 | `58590b2a5f6de6b1e1bee279248e612d80704db9d615651fbdd4a51c96daa091` | v2 archived blob |
| `TurmiteLean/SegmentExtraction.lean` | tracked unchanged | 13393 | `09827b60fbe0332d22c67958cc139e6ed9bd20835a4a54518cb57543de1d5c06` | v2 archived blob |
| `TurmiteLean/SegmentGeometry.lean` | tracked unchanged | 4494 | `4a2d0bd71c79ac3669765f361bf0df9085f2a001c225bcf2b63923914e8cd72a` | v2 archived blob |
| `TurmiteLean/SequentialRepairing.lean` | tracked unchanged | 9828 | `0605ce1418a01ee75dd1c0c6a79b3550b1823a5b26399479b4972684151f9fb1` | v2 archived blob |
| `TurmiteLean/SurgeryComputation.lean` | tracked unchanged | 5181 | `d72833ed94dfc6ba648c8140d8cf63bde158dfb6e1be4875fc1277888a178848` | v2 archived blob |
| `TurmiteLean/TilingConnectivity.lean` | tracked unchanged | 1336 | `67c231424d0833ec99c3941a1a80b148827ff0c5644ab5f8e7df2f17244b0b28` | v2 archived blob |
| `TurmiteLean/TruchetOrientation.lean` | tracked unchanged | 6436 | `a5f839bbfddbfeae650765cf405a0d353cfc71cc2b136efbaad2c3e8e614bcd8` | v2 archived blob |
| `TurmiteLean/TruchetTiles.lean` | tracked unchanged | 2625 | `f298b1a5d11f2c2c0bc8b798efef163271a8a8fafee064b900351beeffbe12da` | v2 archived blob |
| `TurmiteLean/UnaffectedComponents.lean` | tracked unchanged | 6928 | `25a98a24afce38272822dbeedf06981a47545a70a0fc98208242664e57aa18fb` | v2 archived blob |
| `docs/archive_evidence/build.txt` | tracked unchanged | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | v2 archived blob |
| `docs/archive_evidence/command_runs.json` | tracked unchanged | 1669 | `4ab1888d3008405ee957d8f611dbb64501787b4d2210d6927856c8c0149360f7` | v2 archived blob |
| `docs/archive_evidence/final_review.json` | tracked unchanged | 50934 | `630ae5dcbfd8567af1f4430f079825bc4a844ef56a1bf804ac5d4444b627283c` | v2 archived blob |
| `docs/archive_evidence/inclusion_paths.txt` | tracked unchanged | 3776 | `3142db96f2d687037536d85438ee723dc95b115014df9803448eb0a76559ee07` | v2 archived blob |
| `docs/archive_evidence/inspection.json` | tracked unchanged | 44285 | `e733e5dabcfd5da1595aa0b2d3acc440cd949dc9a02d2b5503bfcaa7303b41b5` | v2 archived blob |
| `docs/archive_evidence/integrity_check.json` | tracked unchanged | 5785 | `61a3c9011d4c36bdddafb874fff8c10639a9a6fd6491b8d8f25bbd643bfea0e1` | v2 archived blob |
| `docs/archive_evidence/proposed_commit_message.txt` | tracked unchanged | 624 | `8e9eb5c16899c448b17159170103d2db00830d9d302c86fdc1f057363c75ae05` | v2 archived blob |
| `docs/archive_evidence/proposed_tag_message.txt` | tracked unchanged | 438 | `0d8e001f9a8deb6d676e744e9021bef904a5fa97cb04e16fe76b71921a2519a9` | v2 archived blob |
| `docs/archive_evidence/reproduction_build.txt` | tracked unchanged | 1854 | `ead50d48792bc8a6119972bb72058025c8510930cc76d3a0752b5911994cb9bf` | v2 archived blob |
| `docs/archive_evidence/reproduction_verify.txt` | tracked unchanged | 1999 | `f342f6fe94f07fccecd11d8b559580f72a14091918f404fd3daeff590f6681df` | v2 archived blob |
| `docs/archive_evidence/verify.txt` | tracked unchanged | 1999 | `f342f6fe94f07fccecd11d8b559580f72a14091918f404fd3daeff590f6681df` | v2 archived blob |
| `docs/archive_preparation_report.md` | tracked unchanged | 15058 | `43f803ed3d88cad3b3f487fa5044e2e03380648946c1050258eb34c22d5adc5a` | v2 archived blob |
| `docs/archive_staging_manifest.md` | tracked unchanged | 48043 | `63f1fd25929b45b2792fff8bdc0695679b86cfe02b560d290458935e1f1163af` | v2 archived blob |
| `docs/closure_evidence/baseline_manifest.json` | tracked unchanged | 6681 | `8b3e9c1c9c003fc44189fc00d8b6cacff48b115d8f933196632930a5ecefbe65` | v2 archived blob |
| `docs/closure_evidence/baseline_state.json` | tracked unchanged | 3294 | `cf05aeb7b3fd77d01cbf4b69ea0ece665c647f6b018d5fc73feec11a5dbd5dd8` | v2 archived blob |
| `docs/closure_evidence/c2_comparison.json` | tracked unchanged | 885 | `b7312c869f360493133b7defc7c5c751af222d740b595f8952da9c22f69ecc2b` | v2 archived blob |
| `docs/closure_evidence/c2_kernel_axiom_audit.txt` | tracked unchanged | 134964 | `efd742fc8d5eb637230020b10c97e7aaf91aa778d683381bd99aeb418eba68d5` | v2 archived blob |
| `docs/closure_evidence/c2_statement_checks.lean.txt` | tracked unchanged | 39600 | `558fcb037150ee35a9bebfb34c642dad3526894858684d2e83168a508d1c5656` | v2 archived blob |
| `docs/closure_evidence/c2_theorem_statements.txt` | tracked unchanged | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | v2 archived blob |
| `docs/closure_evidence/c2_verification_log.txt` | tracked unchanged | 1999 | `f342f6fe94f07fccecd11d8b559580f72a14091918f404fd3daeff590f6681df` | v2 archived blob |
| `docs/closure_evidence/catalogue_declarations.json` | tracked unchanged | 4199 | `0d82ca8240b9f05cb179dd5c846638e1cac611fa509ffd90150cc800e1265416` | v2 archived blob |
| `docs/closure_evidence/change_audit.json` | tracked unchanged | 1736 | `f75858b13cd1399c2a3d436223bdc46afce1dc8025c2fc89468410b64474f0b5` | v2 archived blob |
| `docs/closure_evidence/citation_check.json` | tracked unchanged | 75196 | `872f8b974d053ca097ad05a7f1b70376a6155b9c3c8f643aa0202810b1e26d32` | v2 archived blob |
| `docs/closure_evidence/command_runs.json` | tracked unchanged | 1205 | `8ee35bed6f47d16c4c4df7735a33d67c677fa86f18df0c497487b18cff57ef46` | v2 archived blob |
| `docs/closure_evidence/correspondence_declarations.json` | tracked unchanged | 4708 | `2c02aff84c3bc3ba4394ab6af5e192b6fbf8806e026eaf4f2c7150f5cde5c5fc` | v2 archived blob |
| `docs/closure_evidence/declaration_index.json` | tracked unchanged | 337153 | `a4f68c8cb6c192379956adb714be4a05e3c0c01b8d83fda01557dde902587823` | v2 archived blob |
| `docs/closure_evidence/final_build.txt` | tracked unchanged | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | v2 archived blob |
| `docs/closure_evidence/final_c2_comparison.json` | tracked unchanged | 1009 | `064390e61803c29689d0484a542d3d103caf3523dd0c625666da45f328f56eb2` | v2 archived blob |
| `docs/closure_evidence/final_state.json` | tracked unchanged | 4008 | `5345ca74cb9218fd27975098391ace44dd7f253540c4a31c6c0985d52b2dca13` | v2 archived blob |
| `docs/closure_evidence/final_verify.txt` | tracked unchanged | 1999 | `f342f6fe94f07fccecd11d8b559580f72a14091918f404fd3daeff590f6681df` | v2 archived blob |
| `docs/closure_evidence/final_working_tree_manifest.json` | tracked unchanged | 9926 | `ff81f6bced8caad71507b9c4ac38757e0e255ebbe89d5542026763a2e6ba6330` | v2 archived blob |
| `docs/closure_evidence/initial_build.txt` | tracked unchanged | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | v2 archived blob |
| `docs/closure_evidence/initial_verify.txt` | tracked unchanged | 1999 | `f342f6fe94f07fccecd11d8b559580f72a14091918f404fd3daeff590f6681df` | v2 archived blob |
| `docs/closure_evidence/issues_declarations.json` | tracked unchanged | 572 | `ea398f8bbcec487c720fe2659a2d090b68fd93eda8d3a4f013c019cbb91f275c` | v2 archived blob |
| `docs/closure_evidence/manuscript_citations.json` | tracked unchanged | 8663 | `036a274b0aa83b037849015ff270713725117813629dd48f6874c3f8a851251e` | v2 archived blob |
| `docs/closure_evidence/reference_manifest.json` | tracked unchanged | 1429 | `90616388376aa257271d5c66392ac6cd21526de5706e999b81395f8d7c8447a2` | v2 archived blob |
| `docs/closure_evidence/report_declarations.json` | tracked unchanged | 771 | `bd6ab6fc1e84e043270f89299a231cdce2fdd30b5b221a086c1dbbabd82d033a` | v2 archived blob |
| `docs/closure_verification_log.md` | tracked unchanged | 12598 | `db64ef41ce61032deead7f69ee2c204280702fd2f8e1ae9e59fc4f89125c5d2a` | v2 archived blob |
| `docs/formal_theorem_catalogue.md` | tracked unchanged | 36541 | `85c950cf6f3ad3c2202dd31ff075247bf262f3bbcde4ec7a42e21acb2000ec13` | v2 archived blob |
| `docs/initial_programme_closure_report.md` | tracked unchanged | 10064 | `255d546db3e4dc011136c0cdd1a5f445ea99c0fabda55201f0e0a061fe752bdd` | v2 archived blob |
| `docs/kernel_axiom_audit.txt` | tracked unchanged | 134964 | `efd742fc8d5eb637230020b10c97e7aaf91aa778d683381bd99aeb418eba68d5` | v2 archived blob |
| `docs/manuscript_lean_correspondence.md` | tracked unchanged | 57658 | `53d06d70d20f25708046de20e080bb9a1016d05b0c362212a66c609c9fd1c47b` | v2 archived blob |
| `docs/mathematical_specification.md` | tracked unchanged | 6516 | `a6b76527fe0c921b2f5a3a847e454ea3125f54b277c729fb166ddf767c63e70b` | v2 archived blob |
| `docs/milestone_A_report.md` | tracked unchanged | 14590 | `d0abb8b74697f213003bcfa8672f40d7271d8f8af678f79983c2788b2e58fab1` | v2 archived blob |
| `docs/milestone_B1_report.md` | tracked unchanged | 19021 | `932f0891d4c09ccd289517d25d2b09acdaf70045fc9236d00dc88376143506cc` | v2 archived blob |
| `docs/milestone_B1_specification.md` | tracked unchanged | 8169 | `a0685eada73b6849f7694813b99fb4f351ad201269175ba61e7a6e75830a607d` | v2 archived blob |
| `docs/milestone_B2_report.md` | tracked unchanged | 17582 | `844e596ee7b47af8c2c53cd04b9254af78ae0e35d3dddb08a766d1e1cd7dda12` | v2 archived blob |
| `docs/milestone_B2_specification.md` | tracked unchanged | 6208 | `2f5cb61a77ac0774866c5062942a6612a6b986d792edcf6df794e5a6c5be6f60` | v2 archived blob |
| `docs/milestone_C1_geometry_review.md` | tracked unchanged | 5803 | `32d4241cfa755ee9c64beefcef5c5f6a2e3d3175c4d27d608424a020a62094a8` | v2 archived blob |
| `docs/milestone_C1_report.md` | tracked unchanged | 15581 | `955a9107fff516293d342c8640a6e0e643ce7a51c68b4f019fff859664f2ad7b` | v2 archived blob |
| `docs/milestone_C1_specification.md` | tracked unchanged | 4880 | `f16d5c7593d34ff19d959dbc579af7d255e87d184e63f4a57cac932a6e771f82` | v2 archived blob |
| `docs/milestone_C2_baseline_kernel_audit.txt` | tracked unchanged | 100142 | `13086cc36204bad3ef81b8fdcd95fc41cc58c5378f9cb022ab02f4a63ab30ab6` | v2 archived blob |
| `docs/milestone_C2_baseline_theorem_statements.txt` | tracked unchanged | 125472 | `3526d7c7d01f4a617c1ad9b03667bf3f185b24e6ee7f1e2f73a6cbeac5221c1f` | v2 archived blob |
| `docs/milestone_C2_baseline_verification.txt` | tracked unchanged | 1565 | `7ae0aa5ddf673206efee660278de7d7d9ad53985eafdffa85e4b190567a2eead` | v2 archived blob |
| `docs/milestone_C2_report.md` | tracked unchanged | 15700 | `81d2ddbb7229a70e49a25b8d32be4d11191273bc21080abe020817bbefb66fdb` | v2 archived blob |
| `docs/milestone_C2_specification.md` | tracked unchanged | 8121 | `cc4c1662a3766242e74df22765ff62b56a84d16699eecdf0897f7e3b1343820e` | v2 archived blob |
| `docs/phase2_D0_implementation_plan.md` | tracked unchanged | 22328 | `e193ddc9af9bc314e46528d9884acd8fb9d8976915d0272d07f4e7fbe8184cf4` | v2 archived blob |
| `docs/phase2_D0_mathematical_specification.md` | tracked unchanged | 33092 | `9a9d4e451a5837b76a3041a4bc603062bac8893a73c8cb96bb4c996104332425` | v2 archived blob |
| `docs/phase2_D1_evidence/archive_kernel_audit_in_phase2.txt` | tracked unchanged | 134964 | `efd742fc8d5eb637230020b10c97e7aaf91aa778d683381bd99aeb418eba68d5` | v2 archived blob |
| `docs/phase2_D1_evidence/archive_theorem_statements_in_phase2.txt` | tracked unchanged | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | v2 archived blob |
| `docs/phase2_D1_evidence/archived_build.txt` | tracked unchanged | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | v2 archived blob |
| `docs/phase2_D1_evidence/archived_verify.txt` | tracked unchanged | 1999 | `f342f6fe94f07fccecd11d8b559580f72a14091918f404fd3daeff590f6681df` | v2 archived blob |
| `docs/phase2_D1_evidence/auditor_self_check.txt` | tracked unchanged | 222 | `f89c3040299908001ed0c4720f1eb28ea7a6d60e9910b6348f9aff58a0f9f888` | v2 archived blob |
| `docs/phase2_D1_evidence/combined_kernel_axiom_audit.txt` | tracked unchanged | 147538 | `333dfa41a90b17f69974560a93eb97407171fe397e1b82f9f244967e19edf25f` | v2 archived blob |
| `docs/phase2_D1_evidence/compile_All.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D1_evidence/compile_EntryPorts.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D1_evidence/compile_SegmentPermutation.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D1_evidence/final_integrity_check.json` | tracked unchanged | 629 | `89ae8adbad103ccbeefed12434b97ce00b194378b02f5005f3a900ae205cf972` | v2 archived blob |
| `docs/phase2_D1_evidence/phase2_all_constant_statements.txt` | tracked unchanged | 38118 | `37c804644f9aa6922a7186d665a1d8ad8d1ddae6a691f3ae0ed4938e9c184e3a` | v2 archived blob |
| `docs/phase2_D1_evidence/phase2_build.txt` | tracked unchanged | 40 | `947fc11e3753c6dd7ebdcf4a124b121d819c589a07c80f1dc99505b3052ed92c` | v2 archived blob |
| `docs/phase2_D1_evidence/phase2_declarations.json` | tracked unchanged | 16335 | `b58073d7396a78c7ccf2e70c91e44a5d0fd715e269507638a72784af45903516` | v2 archived blob |
| `docs/phase2_D1_evidence/phase2_kernel_axiom_audit.txt` | tracked unchanged | 12574 | `6b15abf3d871e9c07bf1ad24e3f553b8f60f1f7de778f6d806c6dd72d127960c` | v2 archived blob |
| `docs/phase2_D1_evidence/phase2_theorem_statements.txt` | tracked unchanged | 30988 | `3c04b35fc74442176890fbbf2ee4888d8a8383fb18c305dc164c20b60a3bac00` | v2 archived blob |
| `docs/phase2_D1_evidence/preservation_manifest.json` | tracked unchanged | 12230 | `df1ea007ef99f67367d9e0a6a6035928b2033179f69e6475d476dddb350009f9` | v2 archived blob |
| `docs/phase2_D1_evidence/toolchain_lake.txt` | tracked unchanged | 53 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | v2 archived blob |
| `docs/phase2_D1_evidence/toolchain_lean.txt` | tracked unchanged | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | v2 archived blob |
| `docs/phase2_D1_evidence/verification_summary.json` | tracked unchanged | 6728 | `093c2654f3e7e12e74dc2a1527e650b711ee6e4ecbd98e0a0a74bcdbb67f86de` | v2 archived blob |
| `docs/phase2_D1_evidence/verified_source_sha256.json` | tracked unchanged | 753 | `b211eb36ceab61d91c33b3e8c6ebdf2b508e473caf5966fc28aaa4bfc5bcc301` | v2 archived blob |
| `docs/phase2_D1_report.md` | tracked unchanged | 52000 | `1338fb764ac4e92b50998c04867c89c624667d87a921330411f8acfd8d576d32` | v2 archived blob |
| `docs/phase2_D2_evidence/archive_kernel_audit_in_phase2.txt` | tracked unchanged | 134964 | `efd742fc8d5eb637230020b10c97e7aaf91aa778d683381bd99aeb418eba68d5` | v2 archived blob |
| `docs/phase2_D2_evidence/archive_theorem_statements_in_phase2.txt` | tracked unchanged | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | v2 archived blob |
| `docs/phase2_D2_evidence/archived_build.txt` | tracked unchanged | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | v2 archived blob |
| `docs/phase2_D2_evidence/archived_verify.txt` | tracked unchanged | 1999 | `f342f6fe94f07fccecd11d8b559580f72a14091918f404fd3daeff590f6681df` | v2 archived blob |
| `docs/phase2_D2_evidence/baseline_preservation_results.json` | tracked unchanged | 721 | `a64686b1b12dfa9d2be7992f8d6a6ca3c024f16c4560ec1184d531fbb317029b` | v2 archived blob |
| `docs/phase2_D2_evidence/combined_kernel_axiom_audit.txt` | tracked unchanged | 152288 | `e131f4a105578c733c0c578eb7d4df9467d1f05fa59f89136514e9653f25e7e1` | v2 archived blob |
| `docs/phase2_D2_evidence/compile_All.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D2_evidence/compile_EntryPorts.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D2_evidence/compile_OrbitReconstruction.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D2_evidence/compile_OrbitReconstructionExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D2_evidence/compile_SegmentPermutation.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D2_evidence/d2_all_constant_statements.txt` | tracked unchanged | 19834 | `5ea7ef800751ec07893613ce814f22857651769053e7dd622059e2f8e4c2ffc7` | v2 archived blob |
| `docs/phase2_D2_evidence/d2_declaration_statements.txt` | tracked unchanged | 18622 | `f6710585078269f8268ebc36ced17c9d2b622fe0d92c027064a3966fde628bbb` | v2 archived blob |
| `docs/phase2_D2_evidence/d2_declarations.json` | tracked unchanged | 6863 | `4ba5c11acf519f39dfbc620785c4ac141503656bec5f6b0c55cc40659aaabf49` | v2 archived blob |
| `docs/phase2_D2_evidence/d2_kernel_axiom_audit.txt` | tracked unchanged | 4750 | `f23a5947e31436f81ae73bbc9ddc2093187bd0d2ce4c23e519162f1868824f00` | v2 archived blob |
| `docs/phase2_D2_evidence/d2_theorem_statements.txt` | tracked unchanged | 16614 | `301aac0456790abb9aad9d5ec9aa07a1630c76054d927342ad7e5a6c1f3e8949` | v2 archived blob |
| `docs/phase2_D2_evidence/final_git_status.txt` | tracked unchanged | 4195 | `7c6d57899d5c30e60c5bc964c6e99f2caed62debb2befbc131971bf98c24d380` | v2 archived blob |
| `docs/phase2_D2_evidence/final_integrity_check.json` | tracked unchanged | 1518 | `d26b2c6b1a4e04d304dedcad27f8d6050c211e1d0adff8ef9f251fbb81457b61` | v2 archived blob |
| `docs/phase2_D2_evidence/initial/archive_kernel_audit_in_phase2.txt` | tracked unchanged | 134964 | `efd742fc8d5eb637230020b10c97e7aaf91aa778d683381bd99aeb418eba68d5` | v2 archived blob |
| `docs/phase2_D2_evidence/initial/archive_theorem_statements_in_phase2.txt` | tracked unchanged | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | v2 archived blob |
| `docs/phase2_D2_evidence/initial/archived_build.txt` | tracked unchanged | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | v2 archived blob |
| `docs/phase2_D2_evidence/initial/archived_verify.txt` | tracked unchanged | 1999 | `f342f6fe94f07fccecd11d8b559580f72a14091918f404fd3daeff590f6681df` | v2 archived blob |
| `docs/phase2_D2_evidence/initial/combined_kernel_axiom_audit.txt` | tracked unchanged | 147538 | `333dfa41a90b17f69974560a93eb97407171fe397e1b82f9f244967e19edf25f` | v2 archived blob |
| `docs/phase2_D2_evidence/initial/compile_All.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D2_evidence/initial/compile_EntryPorts.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D2_evidence/initial/compile_SegmentPermutation.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D2_evidence/initial/initial_verification_run.txt` | tracked unchanged | 895 | `6022af17adb075c7f2f114f171297a4b2fd510e3550dcc07067b2de112e02a2b` | v2 archived blob |
| `docs/phase2_D2_evidence/initial/phase2_all_constant_statements.txt` | tracked unchanged | 38118 | `37c804644f9aa6922a7186d665a1d8ad8d1ddae6a691f3ae0ed4938e9c184e3a` | v2 archived blob |
| `docs/phase2_D2_evidence/initial/phase2_build.txt` | tracked unchanged | 40 | `947fc11e3753c6dd7ebdcf4a124b121d819c589a07c80f1dc99505b3052ed92c` | v2 archived blob |
| `docs/phase2_D2_evidence/initial/phase2_declarations.json` | tracked unchanged | 16335 | `b58073d7396a78c7ccf2e70c91e44a5d0fd715e269507638a72784af45903516` | v2 archived blob |
| `docs/phase2_D2_evidence/initial/phase2_kernel_axiom_audit.txt` | tracked unchanged | 12574 | `6b15abf3d871e9c07bf1ad24e3f553b8f60f1f7de778f6d806c6dd72d127960c` | v2 archived blob |
| `docs/phase2_D2_evidence/initial/phase2_theorem_statements.txt` | tracked unchanged | 30988 | `3c04b35fc74442176890fbbf2ee4888d8a8383fb18c305dc164c20b60a3bac00` | v2 archived blob |
| `docs/phase2_D2_evidence/initial/toolchain_lake.txt` | tracked unchanged | 53 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | v2 archived blob |
| `docs/phase2_D2_evidence/initial/toolchain_lean.txt` | tracked unchanged | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | v2 archived blob |
| `docs/phase2_D2_evidence/initial/verification_summary.json` | tracked unchanged | 6823 | `c5b657bc4871e3467aa1ccb0526703869ee44c06cecf1856175e5f08196c96ab` | v2 archived blob |
| `docs/phase2_D2_evidence/initial/verified_source_sha256.json` | tracked unchanged | 753 | `8cb8a7813ffdf1467dd1aac95120fa90f1c7cc8cedd6f9506a2de2f5e0439ba6` | v2 archived blob |
| `docs/phase2_D2_evidence/initial_integrity_check.json` | tracked unchanged | 1373 | `06a19874137de86b1313242783b04d59a420df65dcd6fb0183f3b16132cffbe4` | v2 archived blob |
| `docs/phase2_D2_evidence/phase2_all_constant_statements.txt` | tracked unchanged | 57952 | `514e35a9792a53c4ca3206418d81fdab4ef37152cf6c76ec2a0470356e0147b5` | v2 archived blob |
| `docs/phase2_D2_evidence/phase2_build.txt` | tracked unchanged | 40 | `70b2b456e315e07d4d6f9fe6434cc13e2ec65a2ff0d8d43b4fd504e7e6720556` | v2 archived blob |
| `docs/phase2_D2_evidence/phase2_declarations.json` | tracked unchanged | 23195 | `cb73c93402a23003ce29b2e6eb3fa24afdf908e920f7c879db1efda0b0c71744` | v2 archived blob |
| `docs/phase2_D2_evidence/phase2_kernel_axiom_audit.txt` | tracked unchanged | 17324 | `38178f8f2c2bc858369e2d853a8e386f91055feed7dde2a94d8b115ceeef4d76` | v2 archived blob |
| `docs/phase2_D2_evidence/phase2_theorem_statements.txt` | tracked unchanged | 49610 | `8eb5028611a2a1503802ac71f1555124387d53ec503a6d285d9a2bdbbb365b0b` | v2 archived blob |
| `docs/phase2_D2_evidence/preservation_manifest.json` | tracked unchanged | 15975 | `8f24cac64294955e4e323603105d2e9c19c758fbf25dedd3f8f8f756382116ab` | v2 archived blob |
| `docs/phase2_D2_evidence/toolchain_lake.txt` | tracked unchanged | 53 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | v2 archived blob |
| `docs/phase2_D2_evidence/toolchain_lean.txt` | tracked unchanged | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | v2 archived blob |
| `docs/phase2_D2_evidence/verification_run.txt` | tracked unchanged | 1149 | `18da1054cb3698a9e563680b62929c84ac0449066487b36acf7618ec26cffb47` | v2 archived blob |
| `docs/phase2_D2_evidence/verification_summary.json` | tracked unchanged | 8223 | `9112985172e6e2f0df0d343f7127739427b3f4678343980bd22abd3f1d6b7d7f` | v2 archived blob |
| `docs/phase2_D2_evidence/verified_source_sha256.json` | tracked unchanged | 995 | `0baddd5c5e5bd9826c06f775a70e8e9c7ef214a9574e567ff69103b818f3486b` | v2 archived blob |
| `docs/phase2_D2_report.md` | tracked unchanged | 22219 | `8ddf08bb8ace8680db993c5345c695f07bc9feb6ccd6bd02dce68f0e031890e7` | v2 archived blob |
| `docs/phase2_D3_evidence/archive_kernel_audit_in_phase2.txt` | tracked unchanged | 134964 | `efd742fc8d5eb637230020b10c97e7aaf91aa778d683381bd99aeb418eba68d5` | v2 archived blob |
| `docs/phase2_D3_evidence/archive_theorem_statements_in_phase2.txt` | tracked unchanged | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | v2 archived blob |
| `docs/phase2_D3_evidence/archived_build.txt` | tracked unchanged | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | v2 archived blob |
| `docs/phase2_D3_evidence/archived_verify.txt` | tracked unchanged | 1999 | `f342f6fe94f07fccecd11d8b559580f72a14091918f404fd3daeff590f6681df` | v2 archived blob |
| `docs/phase2_D3_evidence/baseline_preservation_results.json` | tracked unchanged | 1310 | `c0adf8e837bebe4a967e40a057e3ce3c793c84a6a6596c838a9a9cabe89726c3` | v2 archived blob |
| `docs/phase2_D3_evidence/combined_kernel_axiom_audit.txt` | tracked unchanged | 163175 | `a1b7c6d7bb845c0fbe631c4337d6e11c87f56bb265131fe8a4ee8302840af04f` | v2 archived blob |
| `docs/phase2_D3_evidence/compile_All.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D3_evidence/compile_EntryPorts.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D3_evidence/compile_IntervalBoundingBox.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D3_evidence/compile_IntervalBoundingBoxExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D3_evidence/compile_IntervalGeometry.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D3_evidence/compile_IntervalSupportReconstruction.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D3_evidence/compile_OrbitReconstruction.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D3_evidence/compile_OrbitReconstructionExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D3_evidence/compile_SegmentPermutation.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D3_evidence/d3_all_constant_statements.txt` | tracked unchanged | 45959 | `52dde0fb3087c7df60f40ea02183580c6e8db33d915850bf527c20010fecc7ed` | v2 archived blob |
| `docs/phase2_D3_evidence/d3_declaration_statements.txt` | tracked unchanged | 44278 | `6bc56667768ab93b4bec204ba792e9130abc78fe21c8a55674e6039ade417098` | v2 archived blob |
| `docs/phase2_D3_evidence/d3_declarations.json` | tracked unchanged | 16063 | `10f4aa5eaae28aea3be1257d94eb56a7dbd5c956d135142e0739da7756311caf` | v2 archived blob |
| `docs/phase2_D3_evidence/d3_kernel_axiom_audit.txt` | tracked unchanged | 10887 | `7b1730bc9552fcba346b0a8eff7c2f0fcabcf195b4af87d6fb9c407e3095bcbc` | v2 archived blob |
| `docs/phase2_D3_evidence/d3_theorem_statements.txt` | tracked unchanged | 39321 | `fb7db2b87a9b0b34ac06dabdd2b056595f4f1d9f99b63dab7719e36870ac3399` | v2 archived blob |
| `docs/phase2_D3_evidence/final_git_status.txt` | tracked unchanged | 7925 | `f91ed826661b47664b92c2626a2d420f7207199222a00d38919a665f09fd3a8b` | v2 archived blob |
| `docs/phase2_D3_evidence/final_integrity_check.json` | tracked unchanged | 1830 | `e8c9a70a419f71c7b3f54581129dec6c55fedf720c3ceb0b7f92e9ba9d36473d` | v2 archived blob |
| `docs/phase2_D3_evidence/initial/archive_kernel_audit_in_phase2.txt` | tracked unchanged | 134964 | `efd742fc8d5eb637230020b10c97e7aaf91aa778d683381bd99aeb418eba68d5` | v2 archived blob |
| `docs/phase2_D3_evidence/initial/archive_theorem_statements_in_phase2.txt` | tracked unchanged | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | v2 archived blob |
| `docs/phase2_D3_evidence/initial/archived_build.txt` | tracked unchanged | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | v2 archived blob |
| `docs/phase2_D3_evidence/initial/archived_verify.txt` | tracked unchanged | 1999 | `f342f6fe94f07fccecd11d8b559580f72a14091918f404fd3daeff590f6681df` | v2 archived blob |
| `docs/phase2_D3_evidence/initial/baseline_preservation_results.json` | tracked unchanged | 721 | `a64686b1b12dfa9d2be7992f8d6a6ca3c024f16c4560ec1184d531fbb317029b` | v2 archived blob |
| `docs/phase2_D3_evidence/initial/combined_kernel_axiom_audit.txt` | tracked unchanged | 152288 | `e131f4a105578c733c0c578eb7d4df9467d1f05fa59f89136514e9653f25e7e1` | v2 archived blob |
| `docs/phase2_D3_evidence/initial/compile_All.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D3_evidence/initial/compile_EntryPorts.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D3_evidence/initial/compile_OrbitReconstruction.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D3_evidence/initial/compile_OrbitReconstructionExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D3_evidence/initial/compile_SegmentPermutation.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D3_evidence/initial/d2_all_constant_statements.txt` | tracked unchanged | 19834 | `5ea7ef800751ec07893613ce814f22857651769053e7dd622059e2f8e4c2ffc7` | v2 archived blob |
| `docs/phase2_D3_evidence/initial/d2_declaration_statements.txt` | tracked unchanged | 18622 | `f6710585078269f8268ebc36ced17c9d2b622fe0d92c027064a3966fde628bbb` | v2 archived blob |
| `docs/phase2_D3_evidence/initial/d2_declarations.json` | tracked unchanged | 6863 | `4ba5c11acf519f39dfbc620785c4ac141503656bec5f6b0c55cc40659aaabf49` | v2 archived blob |
| `docs/phase2_D3_evidence/initial/d2_kernel_axiom_audit.txt` | tracked unchanged | 4750 | `f23a5947e31436f81ae73bbc9ddc2093187bd0d2ce4c23e519162f1868824f00` | v2 archived blob |
| `docs/phase2_D3_evidence/initial/d2_theorem_statements.txt` | tracked unchanged | 16614 | `301aac0456790abb9aad9d5ec9aa07a1630c76054d927342ad7e5a6c1f3e8949` | v2 archived blob |
| `docs/phase2_D3_evidence/initial/initial_verification_run.txt` | tracked unchanged | 1149 | `85fbf1676406e05d746b8e75ca1fa6915f54b5908c4d9e3beab3ca04de9b486f` | v2 archived blob |
| `docs/phase2_D3_evidence/initial/phase2_all_constant_statements.txt` | tracked unchanged | 57952 | `514e35a9792a53c4ca3206418d81fdab4ef37152cf6c76ec2a0470356e0147b5` | v2 archived blob |
| `docs/phase2_D3_evidence/initial/phase2_build.txt` | tracked unchanged | 40 | `70b2b456e315e07d4d6f9fe6434cc13e2ec65a2ff0d8d43b4fd504e7e6720556` | v2 archived blob |
| `docs/phase2_D3_evidence/initial/phase2_declarations.json` | tracked unchanged | 23195 | `cb73c93402a23003ce29b2e6eb3fa24afdf908e920f7c879db1efda0b0c71744` | v2 archived blob |
| `docs/phase2_D3_evidence/initial/phase2_kernel_axiom_audit.txt` | tracked unchanged | 17324 | `38178f8f2c2bc858369e2d853a8e386f91055feed7dde2a94d8b115ceeef4d76` | v2 archived blob |
| `docs/phase2_D3_evidence/initial/phase2_theorem_statements.txt` | tracked unchanged | 49610 | `8eb5028611a2a1503802ac71f1555124387d53ec503a6d285d9a2bdbbb365b0b` | v2 archived blob |
| `docs/phase2_D3_evidence/initial/toolchain_lake.txt` | tracked unchanged | 53 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | v2 archived blob |
| `docs/phase2_D3_evidence/initial/toolchain_lean.txt` | tracked unchanged | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | v2 archived blob |
| `docs/phase2_D3_evidence/initial/verification_summary.json` | tracked unchanged | 8336 | `81003ef93029214923ffe23f4b45ddbff00b6a9b1552c3bb4302482e67e40250` | v2 archived blob |
| `docs/phase2_D3_evidence/initial/verified_source_sha256.json` | tracked unchanged | 995 | `cc2934ffb303a8461eed607ec3a1b61416bc09dc3a9d000a8d76a92c1cee569a` | v2 archived blob |
| `docs/phase2_D3_evidence/initial_integrity_check.json` | tracked unchanged | 1704 | `513ebd009c21d5bf1aac607d034972dedfa9ce28da0b76806f67dbe3c5263f5f` | v2 archived blob |
| `docs/phase2_D3_evidence/phase2_all_constant_statements.txt` | tracked unchanged | 103911 | `3b611766497d33d3f6c84affd4bd342370f51a6cd71dc466543e5db6bdac7d66` | v2 archived blob |
| `docs/phase2_D3_evidence/phase2_build.txt` | tracked unchanged | 40 | `4694603a13fbb6bc89f88682fbb2034bfbe8f1afc035218345315c8848fda515` | v2 archived blob |
| `docs/phase2_D3_evidence/phase2_declarations.json` | tracked unchanged | 39255 | `07aa4d1f1af16d917574a9ba77bb6699ed34eb1599a1efcfd701de5c9eec9a78` | v2 archived blob |
| `docs/phase2_D3_evidence/phase2_kernel_axiom_audit.txt` | tracked unchanged | 28211 | `c8f828712b44add4936e4c3f2e26e93cc7a7855300e9d2d8a87e53375289a3cc` | v2 archived blob |
| `docs/phase2_D3_evidence/phase2_theorem_statements.txt` | tracked unchanged | 93888 | `dc150ed056aa38056a93c87b5e1a0d8c2d9888ea3420461d8619baa95b3002e5` | v2 archived blob |
| `docs/phase2_D3_evidence/preservation_manifest.json` | tracked unchanged | 23664 | `48a42e4cb655fee90fa9973fbefea832cb6e611a3fc9622ac3f129092d6a80f3` | v2 archived blob |
| `docs/phase2_D3_evidence/toolchain_lake.txt` | tracked unchanged | 53 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | v2 archived blob |
| `docs/phase2_D3_evidence/toolchain_lean.txt` | tracked unchanged | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | v2 archived blob |
| `docs/phase2_D3_evidence/verification_run.txt` | tracked unchanged | 1560 | `c224d570f8da0ac27162fd4c840e88e2bfaa9af7994c6c80a03021f8fe0705a1` | v2 archived blob |
| `docs/phase2_D3_evidence/verification_summary.json` | tracked unchanged | 11431 | `1ce238bf8675b1fd8134532df36466793257ae8fa89a298a19e0a861cca03c73` | v2 archived blob |
| `docs/phase2_D3_evidence/verified_source_sha256.json` | tracked unchanged | 1478 | `1238da54e22a798cb4b38e4ca3e61446d649ec7c26f55952bcf38340a3d97d62` | v2 archived blob |
| `docs/phase2_D3_report.md` | tracked unchanged | 31285 | `e89fc05e424e2d9c6f5875dc7b2e65abcd6d05db4223ca74416fd38c233bf801` | v2 archived blob |
| `docs/phase2_D4_implementation_plan.md` | tracked unchanged | 25757 | `8c4dca5c46be7e0211c7f3aaa1e6eb8598422f5935004e18c6fe7c5ce914083e` | v2 archived blob |
| `docs/phase2_D4_mathematical_specification.md` | tracked unchanged | 34264 | `ec6b3af7749f391643ca37db66d93329c0d40e987ab455ebb96542e9e6196135` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint1/ArchiveStatementChecks.lean` | tracked unchanged | 39603 | `79ce3d27b3855ab980babd71c5373cc62fe16327ca8f4c10e6f08f741035f2d5` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint1/ArchiveStatementChecks.txt` | tracked unchanged | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint1/Phase2AllConstantChecks.lean` | tracked unchanged | 17240 | `64eeb953207b9da8076ba80a18ef95edb02d01203728f38b49a2c659bf0fbeab` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint1/Phase2AllConstantChecks.txt` | tracked unchanged | 115107 | `c9bca2bba65f21bb03d03ae3d1a65cb9409218bc4927133d6626239fc71ece64` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint1/Phase2StatementChecks.lean` | tracked unchanged | 14353 | `aeda9167dbc823b992f0be0281a3b6da9a68e18dd9605ddcf392ec9abcb65e67` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint1/Phase2StatementChecks.txt` | tracked unchanged | 101758 | `e9d473a362e5c397351963a7ee3cbf1ea517d0af8aa7e5c4e5c3001ea9f75d09` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint1/archived_build.txt` | tracked unchanged | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint1/combined_kernel_audit.txt` | tracked unchanged | 166923 | `40cecf7ed47270fa6fe0795937ff6d57d177a6dae03ab6406ec7eca8149bbf54` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint1/compile_All.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint1/compile_EntryPorts.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint1/compile_IntervalBoundingBox.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint1/compile_IntervalBoundingBoxExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint1/compile_IntervalGeometry.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint1/compile_IntervalSupportReconstruction.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint1/compile_LocalSwitch.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint1/compile_OrbitReconstruction.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint1/compile_OrbitReconstructionExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint1/compile_SegmentPermutation.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint1/d4b_all_constant_statements.txt` | tracked unchanged | 11196 | `d618fc421f7f7a758cdd4d32c8e3d09f540f0c9c6ea4e25787089ee159938c6f` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint1/d4b_declarations.json` | tracked unchanged | 5614 | `9d7a6d331b16a23784576360df215db41a9dce822ac0f61162dfab719b54d7cd` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint1/d4b_kernel_axiom_audit.txt` | tracked unchanged | 3748 | `fa2a1e66b0a98269e800c7466fbd101be23166751a850162531dcb6ffbba823c` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint1/d4b_theorem_statements.txt` | tracked unchanged | 5964 | `875c80469a70a3e63cc97555ad42e564807d8e3cd18f04dca66c90bbd5c742c8` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint1/lake_version.txt` | tracked unchanged | 53 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint1/lean_version.txt` | tracked unchanged | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint1/phase2_build.txt` | tracked unchanged | 89 | `bc107f3c0503bf2eeb246ed57c577d0f27b7676c5735b5f05e0000921f351db6` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint1/phase2_declarations.json` | tracked unchanged | 44866 | `d575a14c5ec0b6ae2fbd3306651a1ceaebe709fbdef8cc075bf1adaeb3f795af` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint1/verification_summary.json` | tracked unchanged | 8197 | `10a559dd4e903c5b0134360ebbcd6205f29601aaa40c73953ef1b795e4537135` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint1/verified_source_sha256.json` | tracked unchanged | 1565 | `878cd216c30cca24974d3312835165c93e84d5b2170376422fb0d84636ee9839` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint2/ArchiveStatementChecks.lean` | tracked unchanged | 39603 | `79ce3d27b3855ab980babd71c5373cc62fe16327ca8f4c10e6f08f741035f2d5` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint2/ArchiveStatementChecks.txt` | tracked unchanged | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint2/Phase2AllConstantChecks.lean` | tracked unchanged | 21691 | `cface607315dbcc0be241fe4a137f678ab8fed5320ba9532c7b10c0a643df38a` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint2/Phase2AllConstantChecks.txt` | tracked unchanged | 139695 | `4aa8e13a9fa8f8d5af18af8189dd97f8475b7ce3295cc947f960da0d4de00e7b` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint2/Phase2StatementChecks.lean` | tracked unchanged | 18284 | `c795cbc004d46e90f94972d1e6decfefe5e9a7e87917ab25a80ce2d206cd1c08` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint2/Phase2StatementChecks.txt` | tracked unchanged | 124807 | `9b86714f1e0f6f503aa60cb62c98641efaaa8839118d7e87fb8dcc02cdb5cac5` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint2/archived_build.txt` | tracked unchanged | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint2/combined_kernel_audit.txt` | tracked unchanged | 175048 | `76d74edb8f964da5a34449db701144b16d7fe26e5976f12116d8f9ad8d6a0ff3` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint2/compile_All.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint2/compile_CurrentPermutation.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint2/compile_EntryPorts.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint2/compile_IntervalBoundingBox.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint2/compile_IntervalBoundingBoxExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint2/compile_IntervalGeometry.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint2/compile_IntervalSupportReconstruction.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint2/compile_LocalSwitch.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint2/compile_LocalSwitchExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint2/compile_OrbitReconstruction.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint2/compile_OrbitReconstructionExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint2/compile_SegmentPermutation.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint2/d4b_all_constant_statements.txt` | tracked unchanged | 35784 | `df2bca68bab17db39a02bb440025e6f6fcc6288905d71e498317c36aac649562` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint2/d4b_declarations.json` | tracked unchanged | 17673 | `532046a1fa1eb2124b1764401ecf7082f20b3852f2db529ff24d7945c578d503` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint2/d4b_kernel_axiom_audit.txt` | tracked unchanged | 11873 | `db187df613f9b1f91eb3d35a613b16a0c5bf24e84e63fb04e8acf664d74751ed` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint2/d4b_theorem_statements.txt` | tracked unchanged | 24273 | `b38ee1656ed164d98c4bfd2e09c139c9e2868d5a35bba10455c70ab6ef0d1a5e` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint2/lake_version.txt` | tracked unchanged | 53 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint2/lean_version.txt` | tracked unchanged | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint2/phase2_build.txt` | tracked unchanged | 89 | `8d1ccace00805b378056eaad621b64152314e0f95295c1b98b038eb612d964c7` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint2/phase2_declarations.json` | tracked unchanged | 56925 | `8a19f51fa3abeae7a83a0f0aba9bb0abe869c3c93e33df61ff17d927888eda0f` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint2/verification_summary.json` | tracked unchanged | 9473 | `af2809342a00a3d09ffb0d6f7cb0cb4f367159f6ad8a5e4be62c7022335a37d0` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint2/verified_source_sha256.json` | tracked unchanged | 1798 | `06c4cbbfaf174dd8a2b9686fde3a8cec2aea56fad847107bcfd5a902ba16d753` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint3/ArchiveStatementChecks.lean` | tracked unchanged | 39603 | `79ce3d27b3855ab980babd71c5373cc62fe16327ca8f4c10e6f08f741035f2d5` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint3/ArchiveStatementChecks.txt` | tracked unchanged | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint3/Phase2AllConstantChecks.lean` | tracked unchanged | 23953 | `8e615d8ca107f37cb4c4c75c111acbc3cc03f3e827ea8394d8ac311c0187cd69` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint3/Phase2AllConstantChecks.txt` | tracked unchanged | 158283 | `a5bc8dd8fce62a23f282922645414af0668c7f7d53db5ba22de311cd158c6b5f` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint3/Phase2StatementChecks.lean` | tracked unchanged | 19737 | `7f5336b6e0586b61e04bee3006be1b9a7e0df33ceaf8b7ffc6fa56965f2d6f09` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint3/Phase2StatementChecks.txt` | tracked unchanged | 137896 | `5d1f1b638dec9260e8242f0b5c9c22b5b48b7e410bcb7b38a34b14e6bf638354` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint3/archived_build.txt` | tracked unchanged | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint3/combined_kernel_audit.txt` | tracked unchanged | 179410 | `08dc7fb000aa0ae138c104cb959bfdf343a7cfffb01dd823bb62323cea1eb211` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint3/compile_All.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint3/compile_CurrentPermutation.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint3/compile_EntryPorts.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint3/compile_IntervalBoundingBox.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint3/compile_IntervalBoundingBoxExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint3/compile_IntervalGeometry.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint3/compile_IntervalSupportReconstruction.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint3/compile_LocalSwitch.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint3/compile_LocalSwitchExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint3/compile_OrbitReconstruction.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint3/compile_OrbitReconstructionExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint3/compile_SegmentPermutation.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint3/compile_SwitchFactorisation.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint3/d4b_all_constant_statements.txt` | tracked unchanged | 54372 | `84fef0cd4f109b5da6b7a4e6f9975a9b667ff386927347a99f2f049638f20890` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint3/d4b_declarations.json` | tracked unchanged | 22174 | `bc84ff1de6be0baa89a9f1c816e442e9d9f42add83a0f48901a482c9fd6709ac` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint3/d4b_kernel_axiom_audit.txt` | tracked unchanged | 16235 | `77a6f583ba4d6112e5365529b22ee740cbcf9c92cbe07197e59db7afe81ae7ec` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint3/d4b_theorem_statements.txt` | tracked unchanged | 36274 | `efe4c2b3b5c298c277af220db676284e919112a45180771481202055178b33a5` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint3/lake_version.txt` | tracked unchanged | 53 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint3/lean_version.txt` | tracked unchanged | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint3/phase2_build.txt` | tracked unchanged | 89 | `90b8b5bf8666433daa817f01e394b76d117c1417399415819bd6c20c2c6cb52a` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint3/phase2_declarations.json` | tracked unchanged | 61426 | `f4963a6c28ff21105a6b8ddf327f4c969688d64fb30efab9a49421ab568350d7` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint3/verification_summary.json` | tracked unchanged | 10646 | `594f1e0c48bee750a21cbf23ad2d6f4343a968b0190cb8d94fc0e581ec05d6f2` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint3/verified_source_sha256.json` | tracked unchanged | 1915 | `d6dbbb4037148189ad1bd69fab38fab8122687eacc9069e22af2957c49f56df7` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint4/ArchiveStatementChecks.lean` | tracked unchanged | 39603 | `79ce3d27b3855ab980babd71c5373cc62fe16327ca8f4c10e6f08f741035f2d5` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint4/ArchiveStatementChecks.txt` | tracked unchanged | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint4/Phase2AllConstantChecks.lean` | tracked unchanged | 26723 | `8eb629c333926d968b6f17c6ef62a3b20f60163e2d7bb69377cbdd4c75699b1e` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint4/Phase2AllConstantChecks.txt` | tracked unchanged | 177542 | `959050814f47098c04458133ed883df6fd7c7e7b310fac26b1d7159b95b111cc` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint4/Phase2StatementChecks.lean` | tracked unchanged | 21779 | `03f14037fb756a689aca0aea846eb6eafc619d1d62a2a613bb45d86f15fe29f3` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint4/Phase2StatementChecks.txt` | tracked unchanged | 152242 | `ff7ed781df23b12b0ca52ed6548b3b7354dfbec22302f6cbf7ed6830334b43a3` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint4/archived_build.txt` | tracked unchanged | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint4/combined_kernel_audit.txt` | tracked unchanged | 184605 | `a2b2e08ff14acd68a4e08ddb47d78213741c1e9d322a17d997da479ab66e54ea` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint4/compile_All.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint4/compile_CurrentPermutation.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint4/compile_EntryPorts.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint4/compile_IntervalBoundingBox.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint4/compile_IntervalBoundingBoxExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint4/compile_IntervalGeometry.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint4/compile_IntervalSupportReconstruction.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint4/compile_LocalSwitch.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint4/compile_LocalSwitchExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint4/compile_OrbitReconstruction.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint4/compile_OrbitReconstructionExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint4/compile_SegmentPermutation.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint4/compile_SwitchCompatibility.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint4/compile_SwitchFactorisation.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint4/d4b_all_constant_statements.txt` | tracked unchanged | 73631 | `c18a3174c5466251a1035247c24d6e3a37c74266a95753338e9c1f1d43fecbf6` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint4/d4b_declarations.json` | tracked unchanged | 28153 | `80d33377d1dff356935abfdc5936a64a4500f0dbf6c6836bdad11ce74736d2d5` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint4/d4b_kernel_axiom_audit.txt` | tracked unchanged | 21430 | `82be88a71ea9139921ce338a7fa986652b112cb00b806e7ef56cf50f9d500464` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint4/d4b_theorem_statements.txt` | tracked unchanged | 47697 | `7225869ae03b5d6b03139a45c05a3074a96c6799eea93de62397809d1e7fb8a6` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint4/lake_version.txt` | tracked unchanged | 53 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint4/lean_version.txt` | tracked unchanged | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint4/phase2_build.txt` | tracked unchanged | 89 | `463baed833c6278aa7968c00a9809d897a7f66d300e55fb9eab0fbe16ce7f00a` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint4/phase2_declarations.json` | tracked unchanged | 67405 | `5e68c35bcdf37317dfc20308b09730f852db830ae851edce4485ecaf4f97c533` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint4/verification_summary.json` | tracked unchanged | 11746 | `da00d629f544662d6da9f950425eb582e41232fdc03d5b4aa363a007a070c726` | v2 archived blob |
| `docs/phase2_D4b_evidence/checkpoint4/verified_source_sha256.json` | tracked unchanged | 2032 | `5227b37529c257ef43f7afab4c092363fa61bd2d1d2520d5d5e51b1162fe8a7a` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/ArchiveStatementChecks.lean` | tracked unchanged | 39603 | `79ce3d27b3855ab980babd71c5373cc62fe16327ca8f4c10e6f08f741035f2d5` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/ArchiveStatementChecks.txt` | tracked unchanged | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/Phase2AllConstantChecks.lean` | tracked unchanged | 30533 | `359b609335b73315d8ebde8a7e78baa150c6c7f931f3462f16089fb14723ed4c` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/Phase2AllConstantChecks.txt` | tracked unchanged | 208152 | `3673e9712dce28fc6ad586678507055e3feb2da682913ae6cd7a0472a5504da7` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/Phase2StatementChecks.lean` | tracked unchanged | 25292 | `f795f515a62ab38aacf493c105b7428572d8bfb16383f04823174d036fc186cb` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/Phase2StatementChecks.txt` | tracked unchanged | 181685 | `d333e17ee4b86a785ec5a2a2a4e4673a8096b9df2cc3f735b0b079179670d029` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/archive_compile_AffectedPartition.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/archive_compile_AlternatingGraph.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/archive_compile_Basic.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/archive_compile_BoundingBox.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/archive_compile_BoundingBoxCounterexamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/archive_compile_BoundingBoxExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/archive_compile_BoundingBoxReconstruction.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/archive_compile_ComponentCardinality.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/archive_compile_Examples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/archive_compile_ExchangedArcGeometry.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/archive_compile_ExchangedCells.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/archive_compile_FiniteCardinality.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/archive_compile_FiniteCycles.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/archive_compile_GeometricExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/archive_compile_GeometricSkeleton.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/archive_compile_GeometricSupport.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/archive_compile_JoinSplitExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/archive_compile_JoinSplitIdentity.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/archive_compile_Lattice.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/archive_compile_LocalSurgery.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/archive_compile_Matching.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/archive_compile_OrbitCorrespondence.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/archive_compile_ReconstructionBijection.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/archive_compile_ReconstructionConnectivity.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/archive_compile_ReconstructionExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/archive_compile_SegmentExtraction.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/archive_compile_SegmentGeometry.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/archive_compile_SequentialRepairing.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/archive_compile_SurgeryComputation.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/archive_compile_TilingConnectivity.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/archive_compile_TruchetOrientation.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/archive_compile_TruchetTiles.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/archive_compile_TurmiteLean.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/archive_compile_UnaffectedComponents.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/archived_build.txt` | tracked unchanged | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/archived_kernel_audit.txt` | tracked unchanged | 134964 | `efd742fc8d5eb637230020b10c97e7aaf91aa778d683381bd99aeb418eba68d5` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/archived_milestone_preservation.txt` | tracked unchanged | 80 | `247e6b0f93a9055ce9a21ee772f7ec2b783013ef105bfc2b9fb029be1ce3d610` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/archived_statement_checks.txt` | tracked unchanged | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/combined_kernel_audit.txt` | tracked unchanged | 191333 | `b10c561352ad35436b80a21f251c073c5eef2538344e369d4cd253ade9f390ef` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/compile_All.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/compile_CurrentPermutation.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/compile_EntryPorts.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/compile_IntervalBoundingBox.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/compile_IntervalBoundingBoxExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/compile_IntervalGeometry.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/compile_IntervalSupportReconstruction.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/compile_LocalSwitch.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/compile_LocalSwitchExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/compile_OrbitReconstruction.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/compile_OrbitReconstructionExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/compile_SegmentPermutation.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/compile_SwitchCompatibility.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/compile_SwitchFactorisation.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/d4b_all_constant_statements.txt` | tracked unchanged | 104241 | `5ab2bbfe485aba24b61068314eda9a554748a91438016328a2e9036e594b1b4c` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/d4b_declarations.json` | tracked unchanged | 38019 | `172c8b25822c4395485aec9ed77a64886d0fb708ea46200acfaf3ce941864f94` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/d4b_kernel_axiom_audit.txt` | tracked unchanged | 28158 | `846a773001b7a9a5397d81881c80957fc34da96331d3aaf52c60224db0879e34` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/d4b_theorem_statements.txt` | tracked unchanged | 76254 | `63077247d4eb72c03afeb981938c4c69e05a4fcb20a02700be6c198384ee29c9` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/lake_version.txt` | tracked unchanged | 53 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/lean_version.txt` | tracked unchanged | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/phase2_build.txt` | tracked unchanged | 89 | `e8beb3d094ffdbef3ee2a8380a3aff101973ad4b515dca774eb361b04a6a39a0` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/phase2_declarations.json` | tracked unchanged | 77271 | `59454949927a181b56b2ffa229312314f187c2a87d49303a6fec6630594e7a2d` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/verification_summary.json` | tracked unchanged | 25924 | `25c7039b56b453a0b65a379aff23ab1cb8246aa76c805e3d42eea2b7ff49b485` | v2 archived blob |
| `docs/phase2_D4b_evidence/final/verified_source_sha256.json` | tracked unchanged | 2032 | `23406dc3129d2580fc5018c87febb0096548df66da227b205e2830315105dd44` | v2 archived blob |
| `docs/phase2_D4b_evidence/final_integrity_check.json` | tracked unchanged | 6176 | `7aa79fd284535255bc9531390c4760f0270b77010a8fc454abaf5d92a7f9dc66` | v2 archived blob |
| `docs/phase2_D4b_evidence/physical_example_results.json` | tracked unchanged | 36505 | `65556cb39fce486bef00ad6cb7ed84533f04697373a0336f31640e092f941681` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/ArchiveStatementChecks.lean` | tracked unchanged | 39603 | `79ce3d27b3855ab980babd71c5373cc62fe16327ca8f4c10e6f08f741035f2d5` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/ArchiveStatementChecks.txt` | tracked unchanged | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/Phase2AllConstantChecks.lean` | tracked unchanged | 14759 | `3496edc7474df1aeec6d22f0a876958ce259c352ba16931fd103667d85a14dd0` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/Phase2AllConstantChecks.txt` | tracked unchanged | 103911 | `3b611766497d33d3f6c84affd4bd342370f51a6cd71dc466543e5db6bdac7d66` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/Phase2StatementChecks.lean` | tracked unchanged | 12592 | `38de358e1ad099e262dcb51d8eb06670853f13ede5abef31d6d9208e8c8a9517` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/Phase2StatementChecks.txt` | tracked unchanged | 93888 | `dc150ed056aa38056a93c87b5e1a0d8c2d9888ea3420461d8619baa95b3002e5` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/archive_compile_AffectedPartition.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/archive_compile_AlternatingGraph.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/archive_compile_Basic.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/archive_compile_BoundingBox.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/archive_compile_BoundingBoxCounterexamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/archive_compile_BoundingBoxExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/archive_compile_BoundingBoxReconstruction.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/archive_compile_ComponentCardinality.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/archive_compile_Examples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/archive_compile_ExchangedArcGeometry.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/archive_compile_ExchangedCells.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/archive_compile_FiniteCardinality.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/archive_compile_FiniteCycles.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/archive_compile_GeometricExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/archive_compile_GeometricSkeleton.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/archive_compile_GeometricSupport.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/archive_compile_JoinSplitExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/archive_compile_JoinSplitIdentity.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/archive_compile_Lattice.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/archive_compile_LocalSurgery.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/archive_compile_Matching.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/archive_compile_OrbitCorrespondence.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/archive_compile_ReconstructionBijection.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/archive_compile_ReconstructionConnectivity.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/archive_compile_ReconstructionExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/archive_compile_SegmentExtraction.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/archive_compile_SegmentGeometry.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/archive_compile_SequentialRepairing.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/archive_compile_SurgeryComputation.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/archive_compile_TilingConnectivity.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/archive_compile_TruchetOrientation.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/archive_compile_TruchetTiles.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/archive_compile_TurmiteLean.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/archive_compile_UnaffectedComponents.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/archived_build.txt` | tracked unchanged | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/archived_kernel_audit.txt` | tracked unchanged | 134964 | `efd742fc8d5eb637230020b10c97e7aaf91aa778d683381bd99aeb418eba68d5` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/archived_milestone_preservation.txt` | tracked unchanged | 80 | `247e6b0f93a9055ce9a21ee772f7ec2b783013ef105bfc2b9fb029be1ce3d610` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/archived_statement_checks.txt` | tracked unchanged | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/combined_kernel_audit.txt` | tracked unchanged | 163175 | `a1b7c6d7bb845c0fbe631c4337d6e11c87f56bb265131fe8a4ee8302840af04f` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/compile_All.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/compile_EntryPorts.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/compile_IntervalBoundingBox.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/compile_IntervalBoundingBoxExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/compile_IntervalGeometry.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/compile_IntervalSupportReconstruction.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/compile_OrbitReconstruction.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/compile_OrbitReconstructionExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/compile_SegmentPermutation.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/d4b_all_constant_statements.txt` | tracked unchanged | 1 | `01ba4719c80b6fe911b091a7c05124b64eeece964e09c058ef8f9805daca546b` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/d4b_declarations.json` | tracked unchanged | 3 | `37517e5f3dc66819f61f5a7bb8ace1921282415f10551d2defa5c3eb0985b570` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/d4b_kernel_axiom_audit.txt` | tracked unchanged | 1 | `01ba4719c80b6fe911b091a7c05124b64eeece964e09c058ef8f9805daca546b` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/d4b_theorem_statements.txt` | tracked unchanged | 1 | `01ba4719c80b6fe911b091a7c05124b64eeece964e09c058ef8f9805daca546b` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/lake_version.txt` | tracked unchanged | 53 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/lean_version.txt` | tracked unchanged | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/phase2_build.txt` | tracked unchanged | 40 | `4694603a13fbb6bc89f88682fbb2034bfbe8f1afc035218345315c8848fda515` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/phase2_declarations.json` | tracked unchanged | 39255 | `07aa4d1f1af16d917574a9ba77bb6699ed34eb1599a1efcfd701de5c9eec9a78` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/verification_summary.json` | tracked unchanged | 21024 | `4d2866d7a97dbe3d2484c45d0c96bc391f597ab370779a2aa6a1809c95996c9e` | v2 archived blob |
| `docs/phase2_D4b_evidence/preflight/verified_source_sha256.json` | tracked unchanged | 1456 | `89119c0d87bdc5c093c74eba7c5983b58af923930c253244dd1ec4fa20f8243f` | v2 archived blob |
| `docs/phase2_D4b_evidence/preservation_manifest.json` | tracked unchanged | 31674 | `bc69ec715385d7a847728503bcea8be2298d6f4c6edf66ee52c13fa2e3f37c3a` | v2 archived blob |
| `docs/phase2_D4b_report.md` | tracked unchanged | 101404 | `656cd5758d8374fcef0b4ae3b6d6c1a1165285af9f5185e639001d24c8969618` | v2 archived blob |
| `docs/phase2_archive_preparation_report.md` | tracked unchanged | 9018 | `490eafe1f3282a67729d1fa91baf3a751a70208984dd1b6bc3127e563225f5a8` | v2 archived blob |
| `docs/phase2_archive_staging_manifest.md` | tracked unchanged | 312803 | `e3e6f3cb855906f21ef5771f6fd5eebd700afec5b7cda21d56f4726d48d8fa84` | v2 archived blob |
| `docs/phase2_closure_evidence/archive_payload_manifest.json` | tracked unchanged | 441128 | `391ed8293bcb4276a69873df93370381ff56353d20a8077e7c37ba2e559f2e81` | v2 archived blob |
| `docs/phase2_closure_evidence/audit_archive.py` | tracked unchanged | 10036 | `488d5f63fe381b662f516b9968eb9a9222022893dc8e00a0f2c0315812f0372b` | v2 archived blob |
| `docs/phase2_closure_evidence/catalogue_declarations.json` | tracked unchanged | 57187 | `f6066bcb995f9c520bf58d75737726b3437a4aacd4a49a2abd0546437cde56b6` | v2 archived blob |
| `docs/phase2_closure_evidence/cold_rebuild_precheck.json` | tracked unchanged | 420 | `1c5ed6509238917e581fab9e2f030f668eefd476956c62805cb158951d929029` | v2 archived blob |
| `docs/phase2_closure_evidence/final_state.json` | tracked unchanged | 2267 | `2dd3788d72554cfcde42719cdbd0f48ffe7eee230071faa69ad10dd242822887` | v2 archived blob |
| `docs/phase2_closure_evidence/live/ArchiveStatementChecks.lean` | tracked unchanged | 39603 | `79ce3d27b3855ab980babd71c5373cc62fe16327ca8f4c10e6f08f741035f2d5` | v2 archived blob |
| `docs/phase2_closure_evidence/live/ArchiveStatementChecks.txt` | tracked unchanged | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | v2 archived blob |
| `docs/phase2_closure_evidence/live/Phase2AllConstantChecks.lean` | tracked unchanged | 30533 | `359b609335b73315d8ebde8a7e78baa150c6c7f931f3462f16089fb14723ed4c` | v2 archived blob |
| `docs/phase2_closure_evidence/live/Phase2AllConstantChecks.txt` | tracked unchanged | 208152 | `3673e9712dce28fc6ad586678507055e3feb2da682913ae6cd7a0472a5504da7` | v2 archived blob |
| `docs/phase2_closure_evidence/live/Phase2StatementChecks.lean` | tracked unchanged | 25292 | `f795f515a62ab38aacf493c105b7428572d8bfb16383f04823174d036fc186cb` | v2 archived blob |
| `docs/phase2_closure_evidence/live/Phase2StatementChecks.txt` | tracked unchanged | 181685 | `d333e17ee4b86a785ec5a2a2a4e4673a8096b9df2cc3f735b0b079179670d029` | v2 archived blob |
| `docs/phase2_closure_evidence/live/aggregate_build.txt` | tracked unchanged | 40 | `4681a08273185295e24199796e9ac24ff6b51ad79e6303cff0ccd142e5477488` | v2 archived blob |
| `docs/phase2_closure_evidence/live/archived_build.txt` | tracked unchanged | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | v2 archived blob |
| `docs/phase2_closure_evidence/live/archived_kernel_audit.txt` | tracked unchanged | 134964 | `efd742fc8d5eb637230020b10c97e7aaf91aa778d683381bd99aeb418eba68d5` | v2 archived blob |
| `docs/phase2_closure_evidence/live/archived_milestone_preservation.txt` | tracked unchanged | 80 | `247e6b0f93a9055ce9a21ee772f7ec2b783013ef105bfc2b9fb029be1ce3d610` | v2 archived blob |
| `docs/phase2_closure_evidence/live/archived_statement_checks.txt` | tracked unchanged | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | v2 archived blob |
| `docs/phase2_closure_evidence/live/combined_kernel_audit.txt` | tracked unchanged | 191333 | `b10c561352ad35436b80a21f251c073c5eef2538344e369d4cd253ade9f390ef` | v2 archived blob |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_AffectedPartition.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_AlternatingGraph.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_Basic.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_BoundingBox.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_BoundingBoxCounterexamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_BoundingBoxExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_BoundingBoxReconstruction.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_ComponentCardinality.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_Examples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_ExchangedArcGeometry.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_ExchangedCells.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_FiniteCardinality.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_FiniteCycles.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_GeometricExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_GeometricSkeleton.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_GeometricSupport.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_JoinSplitExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_JoinSplitIdentity.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_Lattice.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_LocalSurgery.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_Matching.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_OrbitCorrespondence.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_Phase2_All.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_Phase2_CurrentPermutation.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_Phase2_EntryPorts.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_Phase2_IntervalBoundingBox.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_Phase2_IntervalBoundingBoxExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_Phase2_IntervalGeometry.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_Phase2_IntervalSupportReconstruction.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_Phase2_LocalSwitch.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_Phase2_LocalSwitchExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_Phase2_OrbitReconstruction.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_Phase2_OrbitReconstructionExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_Phase2_SegmentPermutation.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_Phase2_SwitchCompatibility.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_Phase2_SwitchFactorisation.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_ReconstructionBijection.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_ReconstructionConnectivity.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_ReconstructionExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_SegmentExtraction.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_SegmentGeometry.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_SequentialRepairing.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_SurgeryComputation.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_TilingConnectivity.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_TruchetOrientation.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_TruchetTiles.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/live/compile_TurmiteLean_UnaffectedComponents.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/live/lake_version.txt` | tracked unchanged | 53 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | v2 archived blob |
| `docs/phase2_closure_evidence/live/lean_version.txt` | tracked unchanged | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | v2 archived blob |
| `docs/phase2_closure_evidence/live/verification_summary.json` | tracked unchanged | 32035 | `e189848e688de377832adbc30776201b250d65d17f2540f2b236763d2a9f3c0e` | v2 archived blob |
| `docs/phase2_closure_evidence/mathematical_claim_register.json` | tracked unchanged | 85515 | `fa1fb41dc8def2b655db6e6ce599048c834bdab35754272950ef322be51e80c6` | v2 archived blob |
| `docs/phase2_closure_evidence/payload_sync_check.json` | tracked unchanged | 6495 | `7fd57df31f0c081add575d5555879d115dc2f0e170de6e9f64fea6ce8cd5f348` | v2 archived blob |
| `docs/phase2_closure_evidence/preflight_capture_incident.json` | tracked unchanged | 1064 | `4d4b648fb8b38340eb020263f85be9ed29412b9c56778950e29eb3cb116ecf74` | v2 archived blob |
| `docs/phase2_closure_evidence/preflight_manifest.json` | tracked unchanged | 106746 | `f6ead8b8295492e6522e7c17605b12d985f4f66671094f477da1d8a48ab483c3` | v2 archived blob |
| `docs/phase2_closure_evidence/principal_declaration_index.json` | tracked unchanged | 72844 | `fe9bc11fb3e68aa4c00662376068cfe5b763b32b347f07fc4033f5769dd0997a` | v2 archived blob |
| `docs/phase2_closure_evidence/reference_manifest.json` | tracked unchanged | 1363 | `b7d82dd31ec9f14ce4a319539ed7ab89f846fa76fcbbe3079f9f721188363111` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/ArchiveStatementChecks.lean` | tracked unchanged | 39603 | `79ce3d27b3855ab980babd71c5373cc62fe16327ca8f4c10e6f08f741035f2d5` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/ArchiveStatementChecks.txt` | tracked unchanged | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/Phase2AllConstantChecks.lean` | tracked unchanged | 30533 | `359b609335b73315d8ebde8a7e78baa150c6c7f931f3462f16089fb14723ed4c` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/Phase2AllConstantChecks.txt` | tracked unchanged | 208152 | `3673e9712dce28fc6ad586678507055e3feb2da682913ae6cd7a0472a5504da7` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/Phase2StatementChecks.lean` | tracked unchanged | 25292 | `f795f515a62ab38aacf493c105b7428572d8bfb16383f04823174d036fc186cb` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/Phase2StatementChecks.txt` | tracked unchanged | 181685 | `d333e17ee4b86a785ec5a2a2a4e4673a8096b9df2cc3f735b0b079179670d029` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/aggregate_build.txt` | tracked unchanged | 40 | `4681a08273185295e24199796e9ac24ff6b51ad79e6303cff0ccd142e5477488` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/archived_build.txt` | tracked unchanged | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/archived_kernel_audit.txt` | tracked unchanged | 134964 | `efd742fc8d5eb637230020b10c97e7aaf91aa778d683381bd99aeb418eba68d5` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/archived_milestone_preservation.txt` | tracked unchanged | 80 | `247e6b0f93a9055ce9a21ee772f7ec2b783013ef105bfc2b9fb029be1ce3d610` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/archived_statement_checks.txt` | tracked unchanged | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/combined_kernel_audit.txt` | tracked unchanged | 191333 | `b10c561352ad35436b80a21f251c073c5eef2538344e369d4cd253ade9f390ef` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_AffectedPartition.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_AlternatingGraph.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_Basic.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_BoundingBox.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_BoundingBoxCounterexamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_BoundingBoxExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_BoundingBoxReconstruction.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_ComponentCardinality.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_Examples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_ExchangedArcGeometry.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_ExchangedCells.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_FiniteCardinality.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_FiniteCycles.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_GeometricExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_GeometricSkeleton.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_GeometricSupport.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_JoinSplitExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_JoinSplitIdentity.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_Lattice.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_LocalSurgery.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_Matching.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_OrbitCorrespondence.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_Phase2_All.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_Phase2_CurrentPermutation.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_Phase2_EntryPorts.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_Phase2_IntervalBoundingBox.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_Phase2_IntervalBoundingBoxExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_Phase2_IntervalGeometry.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_Phase2_IntervalSupportReconstruction.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_Phase2_LocalSwitch.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_Phase2_LocalSwitchExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_Phase2_OrbitReconstruction.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_Phase2_OrbitReconstructionExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_Phase2_SegmentPermutation.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_Phase2_SwitchCompatibility.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_Phase2_SwitchFactorisation.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_ReconstructionBijection.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_ReconstructionConnectivity.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_ReconstructionExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_SegmentExtraction.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_SegmentGeometry.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_SequentialRepairing.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_SurgeryComputation.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_TilingConnectivity.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_TruchetOrientation.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_TruchetTiles.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/compile_TurmiteLean_UnaffectedComponents.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/lake_version.txt` | tracked unchanged | 53 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/lean_version.txt` | tracked unchanged | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated/verification_summary.json` | tracked unchanged | 32136 | `6415c71474ef3ce435417ab9c68093ad4581326951d62f87aa5c67e531450c4b` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/ArchiveStatementChecks.lean` | tracked unchanged | 39603 | `79ce3d27b3855ab980babd71c5373cc62fe16327ca8f4c10e6f08f741035f2d5` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/ArchiveStatementChecks.txt` | tracked unchanged | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/Phase2AllConstantChecks.lean` | tracked unchanged | 30533 | `359b609335b73315d8ebde8a7e78baa150c6c7f931f3462f16089fb14723ed4c` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/Phase2AllConstantChecks.txt` | tracked unchanged | 208152 | `3673e9712dce28fc6ad586678507055e3feb2da682913ae6cd7a0472a5504da7` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/Phase2StatementChecks.lean` | tracked unchanged | 25292 | `f795f515a62ab38aacf493c105b7428572d8bfb16383f04823174d036fc186cb` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/Phase2StatementChecks.txt` | tracked unchanged | 181685 | `d333e17ee4b86a785ec5a2a2a4e4673a8096b9df2cc3f735b0b079179670d029` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/aggregate_build.txt` | tracked unchanged | 2750 | `b7e9008a374caf2cf3e82375fe6c060bcf72853d9727df3662ff572d5f267d5d` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/archived_build.txt` | tracked unchanged | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/archived_kernel_audit.txt` | tracked unchanged | 134964 | `efd742fc8d5eb637230020b10c97e7aaf91aa778d683381bd99aeb418eba68d5` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/archived_milestone_preservation.txt` | tracked unchanged | 80 | `247e6b0f93a9055ce9a21ee772f7ec2b783013ef105bfc2b9fb029be1ce3d610` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/archived_statement_checks.txt` | tracked unchanged | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/combined_kernel_audit.txt` | tracked unchanged | 191333 | `b10c561352ad35436b80a21f251c073c5eef2538344e369d4cd253ade9f390ef` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_AffectedPartition.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_AlternatingGraph.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_Basic.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_BoundingBox.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_BoundingBoxCounterexamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_BoundingBoxExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_BoundingBoxReconstruction.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_ComponentCardinality.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_Examples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_ExchangedArcGeometry.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_ExchangedCells.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_FiniteCardinality.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_FiniteCycles.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_GeometricExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_GeometricSkeleton.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_GeometricSupport.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_JoinSplitExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_JoinSplitIdentity.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_Lattice.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_LocalSurgery.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_Matching.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_OrbitCorrespondence.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_Phase2_All.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_Phase2_CurrentPermutation.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_Phase2_EntryPorts.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_Phase2_IntervalBoundingBox.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_Phase2_IntervalBoundingBoxExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_Phase2_IntervalGeometry.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_Phase2_IntervalSupportReconstruction.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_Phase2_LocalSwitch.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_Phase2_LocalSwitchExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_Phase2_OrbitReconstruction.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_Phase2_OrbitReconstructionExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_Phase2_SegmentPermutation.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_Phase2_SwitchCompatibility.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_Phase2_SwitchFactorisation.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_ReconstructionBijection.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_ReconstructionConnectivity.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_ReconstructionExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_SegmentExtraction.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_SegmentGeometry.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_SequentialRepairing.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_SurgeryComputation.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_TilingConnectivity.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_TruchetOrientation.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_TruchetTiles.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/compile_TurmiteLean_UnaffectedComponents.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/lake_version.txt` | tracked unchanged | 53 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/lean_version.txt` | tracked unchanged | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | v2 archived blob |
| `docs/phase2_closure_evidence/relocated_clean/verification_summary.json` | tracked unchanged | 32134 | `6b01bc5781dde2e5df6e9edf73d20c0b786aa0c2ee620c58de0bf0f30d90085d` | v2 archived blob |
| `docs/phase2_closure_evidence/relocation_state.json` | tracked unchanged | 78434 | `8afe7f846f9cb82698103883b6367b2032b1e1a97071f6a2ccac18d8a3a3a64f` | v2 archived blob |
| `docs/phase2_closure_evidence/whitespace_precheck.json` | tracked unchanged | 484 | `d0161cd87981ac827decb15b4d95905db326bc52978a9057fdbbf5ebff85f2f1` | v2 archived blob |
| `docs/phase2_closure_manuscript_correspondence.md` | tracked unchanged | 90845 | `83e3ead9f18f5e95b41f0c1c82adece3a791a221c77c53b878f04c0a3e4c598f` | v2 archived blob |
| `docs/phase2_closure_reconciliation_issues.md` | tracked unchanged | 8603 | `59429a78c1b1b4afa163e3b337ced5a362e5db56994be053bb10f2f098c9b683` | v2 archived blob |
| `docs/phase2_formal_theorem_catalogue.md` | tracked unchanged | 66589 | `1bc2fd91820bd0e02135a9845da08c943dfb7a0811afe01f4a723798a38e8017` | v2 archived blob |
| `docs/phase2_initial_closure_report.md` | tracked unchanged | 6796 | `2052bc9932e421a1fa1a24eafee6a575576c852f56e16806903da5dc81872d9b` | v2 archived blob |
| `docs/phase2_release_evidence/accepted_phase2_D4b_report.md.base64` | tracked unchanged | 136988 | `ce7113a851835fa18a9a5db366e594643ae31e9b84c9dd283d79c2cfe7b2f3a7` | v2 archived blob |
| `docs/phase2_release_evidence/accepted_phase2_archive_preparation_report.md.base64` | tracked unchanged | 13228 | `616e8771ed047e81e9da3a37097f080e1a4c9e576714c4e87efa36aebcd49874` | v2 archived blob |
| `docs/phase2_release_evidence/accepted_phase2_archive_staging_manifest.md.base64` | tracked unchanged | 356891 | `dcaaa814c230e918a598e3a75127f263e9666478d8ab471c4b34496d1ac02cf9` | v2 archived blob |
| `docs/phase2_release_evidence/audit_archive_before_release.py` | tracked unchanged | 8282 | `adae330b5f74b28be16cb577e252271fedad6ca25446b13c089c032d9ff8393e` | v2 archived blob |
| `docs/phase2_release_evidence/before_release_archive_payload_manifest.json` | tracked unchanged | 368601 | `e49df1df9a8c45bc8128385b71f82c37f1dbf9b05285501394154ac0b7ae2408` | v2 archived blob |
| `docs/phase2_release_evidence/before_release_final_state.json` | tracked unchanged | 1991 | `29e2b96c67c88c3cd046361cd66dab39ef6c340a992b73095305ea2d910911d4` | v2 archived blob |
| `docs/phase2_release_evidence/before_release_payload_sync_check.json` | tracked unchanged | 6399 | `60f5f7a5be83e27975efc5e3565e2270d05bea55a2e7fdb1121fe733395309ef` | v2 archived blob |
| `docs/phase2_release_evidence/commit_message.txt` | tracked unchanged | 911 | `d567cb085ad3ef7029e2f5072122b31ba357f212a426f257aa347f11e2252082` | v2 archived blob |
| `docs/phase2_release_evidence/final_whitespace_check.json` | tracked unchanged | 246 | `599a25d51507a61e98e10862430603c8ba6ffbc2406ce10f0b380d833a012776` | v2 archived blob |
| `docs/phase2_release_evidence/initial_release_integrity_check.json` | tracked unchanged | 429 | `0f5608fe9a4d87dada1ab2aae457d59e6be5f34aff5459ffa3f56f6c304b3c32` | v2 archived blob |
| `docs/phase2_release_evidence/live/ArchiveStatementChecks.lean` | tracked unchanged | 39603 | `79ce3d27b3855ab980babd71c5373cc62fe16327ca8f4c10e6f08f741035f2d5` | v2 archived blob |
| `docs/phase2_release_evidence/live/ArchiveStatementChecks.txt` | tracked unchanged | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | v2 archived blob |
| `docs/phase2_release_evidence/live/Phase2AllConstantChecks.lean` | tracked unchanged | 30533 | `359b609335b73315d8ebde8a7e78baa150c6c7f931f3462f16089fb14723ed4c` | v2 archived blob |
| `docs/phase2_release_evidence/live/Phase2AllConstantChecks.txt` | tracked unchanged | 208152 | `3673e9712dce28fc6ad586678507055e3feb2da682913ae6cd7a0472a5504da7` | v2 archived blob |
| `docs/phase2_release_evidence/live/Phase2StatementChecks.lean` | tracked unchanged | 25292 | `f795f515a62ab38aacf493c105b7428572d8bfb16383f04823174d036fc186cb` | v2 archived blob |
| `docs/phase2_release_evidence/live/Phase2StatementChecks.txt` | tracked unchanged | 181685 | `d333e17ee4b86a785ec5a2a2a4e4673a8096b9df2cc3f735b0b079179670d029` | v2 archived blob |
| `docs/phase2_release_evidence/live/aggregate_build.txt` | tracked unchanged | 40 | `4681a08273185295e24199796e9ac24ff6b51ad79e6303cff0ccd142e5477488` | v2 archived blob |
| `docs/phase2_release_evidence/live/archived_build.txt` | tracked unchanged | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | v2 archived blob |
| `docs/phase2_release_evidence/live/archived_kernel_audit.txt` | tracked unchanged | 134964 | `efd742fc8d5eb637230020b10c97e7aaf91aa778d683381bd99aeb418eba68d5` | v2 archived blob |
| `docs/phase2_release_evidence/live/archived_milestone_preservation.txt` | tracked unchanged | 80 | `247e6b0f93a9055ce9a21ee772f7ec2b783013ef105bfc2b9fb029be1ce3d610` | v2 archived blob |
| `docs/phase2_release_evidence/live/archived_statement_checks.txt` | tracked unchanged | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | v2 archived blob |
| `docs/phase2_release_evidence/live/combined_kernel_audit.txt` | tracked unchanged | 191333 | `b10c561352ad35436b80a21f251c073c5eef2538344e369d4cd253ade9f390ef` | v2 archived blob |
| `docs/phase2_release_evidence/live/compile_TurmiteLean.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_AffectedPartition.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_AlternatingGraph.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_Basic.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_BoundingBox.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_BoundingBoxCounterexamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_BoundingBoxExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_BoundingBoxReconstruction.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_ComponentCardinality.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_Examples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_ExchangedArcGeometry.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_ExchangedCells.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_FiniteCardinality.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_FiniteCycles.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_GeometricExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_GeometricSkeleton.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_GeometricSupport.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_JoinSplitExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_JoinSplitIdentity.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_Lattice.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_LocalSurgery.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_Matching.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_OrbitCorrespondence.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_Phase2_All.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_Phase2_CurrentPermutation.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_Phase2_EntryPorts.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_Phase2_IntervalBoundingBox.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_Phase2_IntervalBoundingBoxExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_Phase2_IntervalGeometry.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_Phase2_IntervalSupportReconstruction.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_Phase2_LocalSwitch.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_Phase2_LocalSwitchExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_Phase2_OrbitReconstruction.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_Phase2_OrbitReconstructionExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_Phase2_SegmentPermutation.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_Phase2_SwitchCompatibility.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_Phase2_SwitchFactorisation.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_ReconstructionBijection.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_ReconstructionConnectivity.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_ReconstructionExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_SegmentExtraction.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_SegmentGeometry.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_SequentialRepairing.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_SurgeryComputation.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_TilingConnectivity.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_TruchetOrientation.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_TruchetTiles.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/live/compile_TurmiteLean_UnaffectedComponents.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/live/lake_version.txt` | tracked unchanged | 53 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | v2 archived blob |
| `docs/phase2_release_evidence/live/lean_version.txt` | tracked unchanged | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | v2 archived blob |
| `docs/phase2_release_evidence/live/verification_summary.json` | tracked unchanged | 32196 | `e6ce7a7069117a82ed0a04e38237e8e549011f7d361f17f11c1cf4df1055dc47` | v2 archived blob |
| `docs/phase2_release_evidence/pre_release_manifest.json` | tracked unchanged | 99125 | `b7dd95baf73f285ffa84a118fbdcf9996f18f5e3a1618bd89b48fa1e9007ccf6` | v2 archived blob |
| `docs/phase2_release_evidence/release_preservation_exception.json` | tracked unchanged | 851 | `105651631139873944abedd6e160a98f6dcd4ba59ddb91172155740463306ac3` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/ArchiveStatementChecks.lean` | tracked unchanged | 39603 | `79ce3d27b3855ab980babd71c5373cc62fe16327ca8f4c10e6f08f741035f2d5` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/ArchiveStatementChecks.txt` | tracked unchanged | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/Phase2AllConstantChecks.lean` | tracked unchanged | 30533 | `359b609335b73315d8ebde8a7e78baa150c6c7f931f3462f16089fb14723ed4c` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/Phase2AllConstantChecks.txt` | tracked unchanged | 208152 | `3673e9712dce28fc6ad586678507055e3feb2da682913ae6cd7a0472a5504da7` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/Phase2StatementChecks.lean` | tracked unchanged | 25292 | `f795f515a62ab38aacf493c105b7428572d8bfb16383f04823174d036fc186cb` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/Phase2StatementChecks.txt` | tracked unchanged | 181685 | `d333e17ee4b86a785ec5a2a2a4e4673a8096b9df2cc3f735b0b079179670d029` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/aggregate_build.txt` | tracked unchanged | 2749 | `07eda80323bf9a1ed817011653ed164cb86d2c795041be4eae97d3aaae109986` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/archived_build.txt` | tracked unchanged | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/archived_kernel_audit.txt` | tracked unchanged | 134964 | `efd742fc8d5eb637230020b10c97e7aaf91aa778d683381bd99aeb418eba68d5` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/archived_milestone_preservation.txt` | tracked unchanged | 80 | `247e6b0f93a9055ce9a21ee772f7ec2b783013ef105bfc2b9fb029be1ce3d610` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/archived_statement_checks.txt` | tracked unchanged | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/combined_kernel_audit.txt` | tracked unchanged | 191333 | `b10c561352ad35436b80a21f251c073c5eef2538344e369d4cd253ade9f390ef` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_AffectedPartition.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_AlternatingGraph.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_Basic.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_BoundingBox.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_BoundingBoxCounterexamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_BoundingBoxExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_BoundingBoxReconstruction.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_ComponentCardinality.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_Examples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_ExchangedArcGeometry.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_ExchangedCells.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_FiniteCardinality.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_FiniteCycles.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_GeometricExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_GeometricSkeleton.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_GeometricSupport.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_JoinSplitExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_JoinSplitIdentity.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_Lattice.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_LocalSurgery.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_Matching.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_OrbitCorrespondence.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_Phase2_All.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_Phase2_CurrentPermutation.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_Phase2_EntryPorts.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_Phase2_IntervalBoundingBox.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_Phase2_IntervalBoundingBoxExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_Phase2_IntervalGeometry.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_Phase2_IntervalSupportReconstruction.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_Phase2_LocalSwitch.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_Phase2_LocalSwitchExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_Phase2_OrbitReconstruction.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_Phase2_OrbitReconstructionExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_Phase2_SegmentPermutation.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_Phase2_SwitchCompatibility.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_Phase2_SwitchFactorisation.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_ReconstructionBijection.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_ReconstructionConnectivity.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_ReconstructionExamples.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_SegmentExtraction.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_SegmentGeometry.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_SequentialRepairing.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_SurgeryComputation.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_TilingConnectivity.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_TruchetOrientation.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_TruchetTiles.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/compile_TurmiteLean_UnaffectedComponents.txt` | tracked unchanged | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/lake_version.txt` | tracked unchanged | 53 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/lean_version.txt` | tracked unchanged | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | v2 archived blob |
| `docs/phase2_release_evidence/relocated_clean/verification_summary.json` | tracked unchanged | 32238 | `dd52592f0ce58999926fd445bd1a67f145ad840c2c44583407e93fae2abeec07` | v2 archived blob |
| `docs/phase2_release_evidence/relocation_cleanup.json` | tracked unchanged | 428 | `0eb3f2f56f993c05bd735eee2c7f7d1b70e384aef5b9bddcebbfefc2078fbc7a` | v2 archived blob |
| `docs/phase2_release_evidence/relocation_precheck.json` | tracked unchanged | 342 | `f1b0e02e47af7e2ac88a07d37e56118ac9a5e371ff3cd3d2a41487137f262366` | v2 archived blob |
| `docs/phase2_release_evidence/stage1_completion.json` | tracked unchanged | 1689 | `b96291d32eab0e3c98d1174b0a8d7d6d8e143e1ea4cf0a969e3d1d209db02f2f` | v2 archived blob |
| `docs/phase2_release_evidence/stage1_preservation_check.json` | tracked unchanged | 1370 | `d5765e8db27e9d079c1d56b411072c03821daf80bf7a7017459568fc2c59e6c3` | v2 archived blob |
| `docs/phase2_release_evidence/tag_message.txt` | tracked unchanged | 665 | `3d22e52e22cf3b51a747f89f93fd5e6d9dc5b098cd456fb0ad4cf1b8dd046e44` | v2 archived blob |
| `docs/phase2_release_evidence/verify_archive_payload.py` | tracked unchanged | 3257 | `4a20b624fa4be1f4487db32f8c2b9b2d5c99b86421e32c97c9fbc0a9856c7373` | v2 archived blob |
| `docs/phase2_release_evidence/whitespace_classifier_incident.json` | tracked unchanged | 497 | `3a91121112751b14440d0ca7c9ff879fb447f4a4c926fd78d4085fc7ac8627c6` | v2 archived blob |
| `docs/phase2_release_integrity_note.md` | tracked unchanged | 2951 | `117a6624d5ec5a79d7f35f3543db5890979095f9e155f26eaba3a315106870ee` | v2 archived blob |
| `docs/phase3_D5a_implementation_plan.md` | addition | 24327 | `291650b7942bbbbf90bd40df3c4114ddb34ddf99088096957a5990e606526c34` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5a_mathematical_specification.md` | addition | 60064 | `b269cff4827feb422760d3406e45d8b933eefd6c0686fb4249e33f53f9c311c6` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/completion_checks.json` | addition | 1004 | `0d5fa08def3a27c2b10550dd7c0c7468323c20c285f5acb7c1b838612e084917` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/Phase3AllConstantChecks.lean` | addition | 4310 | `4c4dcf0e5036a25a85899fcd209a6d1055eb74cfca56a3f7d9bfc86f32fedb67` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/Phase3AllConstantChecks.txt` | addition | 26790 | `3f2776b71f97136f2acb4487bee7dcd7625857e6b1e3a8ab5b13d714c6e3981f` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/Phase3StatementChecks.lean` | addition | 3997 | `62294b7cf687c959cbffc58df12b32f613d883ef909694060ce3731f5879d98e` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/Phase3StatementChecks.txt` | addition | 25604 | `1f12175384c0bd13cdd0f6c639ac8059f8452610d09741dd09f99e679ae10102` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/PreservedArchiveStatementChecks.lean` | addition | 39560 | `c155dab2b11aeb6e7c851bec5956a23c40f05d8588e42e27763e634decb5f770` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/PreservedArchiveStatementChecks.txt` | addition | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/PreservedPhase2AllConstantChecks.lean` | addition | 30490 | `35b9313a1601da691c543699462927dfae8ceb78707053762ccb11a0d2fceecc` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/PreservedPhase2AllConstantChecks.txt` | addition | 208152 | `3673e9712dce28fc6ad586678507055e3feb2da682913ae6cd7a0472a5504da7` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/PreservedPhase2StatementChecks.lean` | addition | 25249 | `041fdd1e0c68c9c6d5158d1b59ed9a4d2f488d65945988fa424d131e8e84b195` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/PreservedPhase2StatementChecks.txt` | addition | 181685 | `d333e17ee4b86a785ec5a2a2a4e4673a8096b9df2cc3f735b0b079179670d029` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/ArchiveStatementChecks.lean` | addition | 39603 | `79ce3d27b3855ab980babd71c5373cc62fe16327ca8f4c10e6f08f741035f2d5` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/ArchiveStatementChecks.txt` | addition | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/Phase2AllConstantChecks.lean` | addition | 30533 | `359b609335b73315d8ebde8a7e78baa150c6c7f931f3462f16089fb14723ed4c` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/Phase2AllConstantChecks.txt` | addition | 208152 | `3673e9712dce28fc6ad586678507055e3feb2da682913ae6cd7a0472a5504da7` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/Phase2StatementChecks.lean` | addition | 25292 | `f795f515a62ab38aacf493c105b7428572d8bfb16383f04823174d036fc186cb` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/Phase2StatementChecks.txt` | addition | 181685 | `d333e17ee4b86a785ec5a2a2a4e4673a8096b9df2cc3f735b0b079179670d029` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/aggregate_build.txt` | addition | 40 | `4681a08273185295e24199796e9ac24ff6b51ad79e6303cff0ccd142e5477488` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/archived_build.txt` | addition | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/archived_kernel_audit.txt` | addition | 134964 | `efd742fc8d5eb637230020b10c97e7aaf91aa778d683381bd99aeb418eba68d5` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/archived_milestone_preservation.txt` | addition | 80 | `247e6b0f93a9055ce9a21ee772f7ec2b783013ef105bfc2b9fb029be1ce3d610` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/archived_statement_checks.txt` | addition | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/combined_kernel_audit.txt` | addition | 191333 | `b10c561352ad35436b80a21f251c073c5eef2538344e369d4cd253ade9f390ef` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_AffectedPartition.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_AlternatingGraph.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_Basic.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_BoundingBox.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_BoundingBoxCounterexamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_BoundingBoxExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_BoundingBoxReconstruction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_ComponentCardinality.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_Examples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_ExchangedArcGeometry.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_ExchangedCells.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_FiniteCardinality.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_FiniteCycles.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_GeometricExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_GeometricSkeleton.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_GeometricSupport.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_JoinSplitExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_JoinSplitIdentity.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_Lattice.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_LocalSurgery.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_Matching.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_OrbitCorrespondence.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_All.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_CurrentPermutation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_EntryPorts.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBox.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBoxExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_IntervalGeometry.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_IntervalSupportReconstruction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitch.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitchExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstruction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstructionExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_SegmentPermutation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_SwitchCompatibility.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_SwitchFactorisation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_ReconstructionBijection.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_ReconstructionConnectivity.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_ReconstructionExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_SegmentExtraction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_SegmentGeometry.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_SequentialRepairing.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_SurgeryComputation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_TilingConnectivity.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_TruchetOrientation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_TruchetTiles.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_UnaffectedComponents.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/lake_version.txt` | addition | 53 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/lean_version.txt` | addition | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly/verification_summary.json` | addition | 32198 | `832754ed6a9d191016241d15710663d368696ae1ea0f00fffedfaacac9e2cbf9` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/archive_readonly_verification.txt` | addition | 2259 | `f92918f6f5fbb7454ce27a22ffdeb4c648738c4e7da0b17c06ca53ad5dad1409` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/combined_kernel_audit.txt` | addition | 198564 | `a2bc51ee12020f4669e36c67bb45a31030d800a72b5742d093d92a51cac01ad5` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/compile_All.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/compile_LocalIncidence.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/compile_LocalIncidenceExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/lake_build.txt` | addition | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/lake_version.txt` | addition | 53 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/lean_version.txt` | addition | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/output_hashes.json` | addition | 10778 | `0d8c1f7aa7dd5a77ba9afe692f687aaf1fda5b2177db99265ce0de9a5f2583e3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/phase3_build.txt` | addition | 40 | `4694603a13fbb6bc89f88682fbb2034bfbe8f1afc035218345315c8848fda515` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/phase3_declarations.json` | addition | 11877 | `e1f986250d7c2932334a0801b67b1af9b922b71b416b1715024d77797d299abf` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/phase3_generated_constants.json` | addition | 298 | `ccd93291203022937b3b6fb5ef525100b57a8b655a7b22c4212be1baafbaaa32` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/phase3_kernel_audit.txt` | addition | 7231 | `58ed1a05c5d788f82580a83922c44bc673ccb4c4c2fc7260fcc3210121cd8b70` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/phase3_theorem_statements.txt` | addition | 22789 | `339e26cf36d21d8795d3986d067abdbf432ac0bf933e3c9bf7242f35f609e8c3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/physical_example_results.json` | addition | 18165 | `3196a38625264a4250075d04d89d062b3a518645811aeadccd55ce23dbf7bc84` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/preservation_results.json` | addition | 667 | `17ec8b3854dd1a141b31b0cba7122535fbba83f0d82e065f72f23121f89d6361` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/final/verification_summary.json` | addition | 7343 | `c90a914a31486412e42151ac85d8a5e0e4f5e05ed22dedd8cd6c68e6fbdecb1c` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_evidence/preservation_manifest.json` | addition | 123004 | `fd91f7a1c72bfed02e4102e04bc0c09a22ac6b64f0080b446151f75c66b99045` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b1_report.md` | addition | 47362 | `9a4ddfd36e191cc72cd49a84fc72db7462e567411e53406091275367580f2c08` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/completion_checks.json` | addition | 9893 | `6d82819563dae9cd3b4edcc872f5382f82ad35b409a86243bff991ea89090915` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/D5b2_all_constant_statements.txt` | addition | 38010 | `613e77f3965a7d026c0216df5534b12dcdb217a9805e176ff26f151529ad4506` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/D5b2_declaration_statements.txt` | addition | 29056 | `f7eccf251f08cc42f309ff464774b87071108f145af6415b6be37fdb0f594a87` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/D5b2_declarations.json` | addition | 12021 | `6f0efbc93f74907c5288d527bf480541ebdb74ea42bade1f76cf9573ccf05699` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/D5b2_generated_constants.json` | addition | 896 | `d143ea9698489a189f0d25c30f91f4ef42d4b24f4e2b3ff2400c86221ecb640c` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/D5b2_kernel_audit.txt` | addition | 9062 | `ab0c7a52008b26886e67ce84725e8e38332fe3e0349b30819f63ca5d6fad817c` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/D5b2_theorem_statements.txt` | addition | 24295 | `131075827a9f8fa3043ec31097cc36b3d43bd830ee8b8b428d436748070189dc` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/Phase3AllConstantChecks.lean` | addition | 9169 | `7c22a46ed6cb881aa95488244e1338fed4a63edf7694a0f913bfd4135eb17363` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/Phase3AllConstantChecks.txt` | addition | 64800 | `6493e407d64168cdb77cbbd164ce2ee04c1ba66443ffb376bebbe329258e4e58` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/Phase3StatementChecks.lean` | addition | 7909 | `a362b10d1a52745a8588c10538c339632a03b8fd1679eabafa1d866fdfe7ee56` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/Phase3StatementChecks.txt` | addition | 54660 | `323b2f10c9002668e760bb2db29b16c2930f65aeead6dbf319fc6a047080a7b6` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/PreservedArchiveStatementChecks.lean` | addition | 39560 | `c155dab2b11aeb6e7c851bec5956a23c40f05d8588e42e27763e634decb5f770` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/PreservedArchiveStatementChecks.txt` | addition | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/PreservedPhase2AllConstantChecks.lean` | addition | 30490 | `35b9313a1601da691c543699462927dfae8ceb78707053762ccb11a0d2fceecc` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/PreservedPhase2AllConstantChecks.txt` | addition | 208152 | `3673e9712dce28fc6ad586678507055e3feb2da682913ae6cd7a0472a5504da7` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/PreservedPhase2StatementChecks.lean` | addition | 25249 | `041fdd1e0c68c9c6d5158d1b59ed9a4d2f488d65945988fa424d131e8e84b195` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/PreservedPhase2StatementChecks.txt` | addition | 181685 | `d333e17ee4b86a785ec5a2a2a4e4673a8096b9df2cc3f735b0b079179670d029` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/ArchiveStatementChecks.lean` | addition | 39603 | `79ce3d27b3855ab980babd71c5373cc62fe16327ca8f4c10e6f08f741035f2d5` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/ArchiveStatementChecks.txt` | addition | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/Phase2AllConstantChecks.lean` | addition | 30533 | `359b609335b73315d8ebde8a7e78baa150c6c7f931f3462f16089fb14723ed4c` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/Phase2AllConstantChecks.txt` | addition | 208152 | `3673e9712dce28fc6ad586678507055e3feb2da682913ae6cd7a0472a5504da7` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/Phase2StatementChecks.lean` | addition | 25292 | `f795f515a62ab38aacf493c105b7428572d8bfb16383f04823174d036fc186cb` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/Phase2StatementChecks.txt` | addition | 181685 | `d333e17ee4b86a785ec5a2a2a4e4673a8096b9df2cc3f735b0b079179670d029` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/aggregate_build.txt` | addition | 40 | `4681a08273185295e24199796e9ac24ff6b51ad79e6303cff0ccd142e5477488` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/archived_build.txt` | addition | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/archived_kernel_audit.txt` | addition | 134964 | `efd742fc8d5eb637230020b10c97e7aaf91aa778d683381bd99aeb418eba68d5` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/archived_milestone_preservation.txt` | addition | 80 | `247e6b0f93a9055ce9a21ee772f7ec2b783013ef105bfc2b9fb029be1ce3d610` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/archived_statement_checks.txt` | addition | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/combined_kernel_audit.txt` | addition | 191333 | `b10c561352ad35436b80a21f251c073c5eef2538344e369d4cd253ade9f390ef` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_AffectedPartition.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_AlternatingGraph.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_Basic.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_BoundingBox.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_BoundingBoxCounterexamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_BoundingBoxExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_BoundingBoxReconstruction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_ComponentCardinality.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_Examples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_ExchangedArcGeometry.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_ExchangedCells.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_FiniteCardinality.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_FiniteCycles.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_GeometricExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_GeometricSkeleton.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_GeometricSupport.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_JoinSplitExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_JoinSplitIdentity.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_Lattice.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_LocalSurgery.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_Matching.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_OrbitCorrespondence.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_All.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_CurrentPermutation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_EntryPorts.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBox.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBoxExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_IntervalGeometry.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_IntervalSupportReconstruction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitch.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitchExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstruction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstructionExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_SegmentPermutation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_SwitchCompatibility.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_SwitchFactorisation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_ReconstructionBijection.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_ReconstructionConnectivity.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_ReconstructionExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_SegmentExtraction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_SegmentGeometry.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_SequentialRepairing.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_SurgeryComputation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_TilingConnectivity.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_TruchetOrientation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_TruchetTiles.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_UnaffectedComponents.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/lake_version.txt` | addition | 53 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/lean_version.txt` | addition | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly/verification_summary.json` | addition | 32197 | `0969b22edce0dc9701e252ea151206134457f18c3c3e9ffbf5d159de2824f5eb` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/archive_readonly_verification.txt` | addition | 2259 | `f92918f6f5fbb7454ce27a22ffdeb4c648738c4e7da0b17c06ca53ad5dad1409` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/combined_kernel_audit.txt` | addition | 207626 | `3b1b2273a16b3b878dc0c837b48e2418d1f4531f8adff7efab2c83860f739748` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/compile_All.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/compile_LocalIncidence.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/compile_LocalIncidenceExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/compile_RoutingHypergraph.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/compile_RoutingHypergraphExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/lake_build.txt` | addition | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/lake_version.txt` | addition | 53 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/lean_version.txt` | addition | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/output_hashes.json` | addition | 11591 | `b24773e9fd3adfbf067d04d1efc5f7f273420b8f5db5acdf4d2f2236846602b7` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/phase3_build.txt` | addition | 40 | `266ef5aaf5a9c7a106f14b574098b1d4bfa753e62bf5d4ced28c4048b94676be` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/phase3_declarations.json` | addition | 23895 | `9a70c6a8fb2a0a5e4d9f8d0f8f1418ffd03e8cbede51e07688ad4f302b1f8b44` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/phase3_generated_constants.json` | addition | 1191 | `5c38c28334d5d3b06cb9dc167c5b6f03de373fee457e796543d2077b67ecbcf8` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/phase3_kernel_audit.txt` | addition | 16293 | `37fd5e22aee1bec301ca34bcb1a6cea3fdd32adda3a0034fa65e7aa36003348a` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/physical_example_results.json` | addition | 14405 | `536db3ba720f3198c231c48a7f8b2e7cf0989894155f389e1db819e18364135a` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/preservation_results.json` | addition | 1497 | `447c22331dbee65ca054edc7d57adc7234b823338f5716fbe5717baabdef2905` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/verification_summary.json` | addition | 8865 | `5feaa8684882f08dbc4b03c121c4275e7f5ed2d7f6d49daa6fecd52f2e1729bb` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/final/whitespace_checks.json` | addition | 389 | `e56bcf28ffe3f7d9876cf76f059d8196e4a0355181f70bcf909e5e7b0e9fc19c` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_evidence/preservation_manifest.json` | addition | 285129 | `6c50ddbad2b9b5dfe760a741388d792053d3a543c6c5f6f62212c1807210edb2` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b2_report.md` | addition | 52244 | `a19d347aeeee9488e46a8f7b392443ae78a198f4d5b6bff38ed0585b2970adb5` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/C1_certificate.json` | addition | 1349 | `a318ecce289b537cfd4fa0b3c6acc8adda51e97cf9d981b9b3734e0c70852c1c` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/checkpoints/checkpoint1/AllChecks.lean` | addition | 11962 | `8aafc409a64e5bf1cef75c6ef01de38b30a0f73b7e847cf70bacd6641da48668` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/checkpoints/checkpoint1/NamedChecks.lean` | addition | 9302 | `53b7b18c94530cc98778ea514ebd908a4d6438648db45fd8974c287ec0972c5e` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/checkpoints/checkpoint1/aggregate_build.txt` | addition | 40 | `adf17e507983f601d09d4a95a0925646c76e89af65f7a62813ae352e4a27afca` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/checkpoints/checkpoint1/all_types.txt` | addition | 86584 | `5b97060202b0edba36865ccfe45c8b4a56c5f4e3f42452bc5f76627ad3abf053` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/checkpoints/checkpoint1/declarations.json` | addition | 28589 | `8433a24c345b4a56befe11171731383ac5523f9494a28a59c250e392ac1e3a6f` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/checkpoints/checkpoint1/kernel.txt` | addition | 212884 | `22f618797bf438ddbe13cb93acc46a1d5fd5993df9ffafd671549e9aa32946bc` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/checkpoints/checkpoint1/lake_build.txt` | addition | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/checkpoints/checkpoint1/named_types.txt` | addition | 64548 | `06e5f0609566c3dea4ef06765b939a81406c2fb21b8dc7d9ba17ea4c41553211` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/checkpoints/checkpoint1/summary.json` | addition | 1371 | `2a087a15e4f83ac20758e9a5cdf88d1b95f86375d3ac682206611c4607eeb001` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/checkpoints/checkpoint2/AllChecks.lean` | addition | 13175 | `e7ed2d90116b30f3a4343c05bc7f32d00d8e2a7e47cd2156d687c2738fac8759` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/checkpoints/checkpoint2/NamedChecks.lean` | addition | 10139 | `d16f5e0899dc00fbfe41e778e32c278445b4d7cbdeb664c849b1a6b076ba84f6` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/checkpoints/checkpoint2/aggregate_build.txt` | addition | 40 | `adf17e507983f601d09d4a95a0925646c76e89af65f7a62813ae352e4a27afca` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/checkpoints/checkpoint2/all_types.txt` | addition | 95098 | `6c2a94410556dec1348bf809e1fd094ad6173f415f0089a4cd99915678885d36` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/checkpoints/checkpoint2/declarations.json` | addition | 31098 | `f40648982d9b3dfa09d13b04cb6fe3b0f2327dfaaffd97c38421e97c3c0bf3a8` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/checkpoints/checkpoint2/kernel.txt` | addition | 215125 | `c4a16f72f2a408b99685eaeb44d76287148b7904a420855679722b971b305503` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/checkpoints/checkpoint2/lake_build.txt` | addition | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/checkpoints/checkpoint2/named_types.txt` | addition | 71064 | `85479ed744be9c31a9ed09908d7d2e04858b86fa5f247f893c16e9421fe2f620` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/checkpoints/checkpoint2/summary.json` | addition | 1371 | `696b04220ae21dee84599af05b35477470ecca84f4c442f89ac9737170e3da35` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/checkpoints/checkpoint3/AllChecks.lean` | addition | 15215 | `2d09d004dd341b6ebe1c0bd5be65b99d75bde0533fbbcfff91da17f961379ec3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/checkpoints/checkpoint3/NamedChecks.lean` | addition | 11426 | `bafd9cffbd5300d753da68b2c543ce8625647e07a162a4fc8d2d380ba81d87d3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/checkpoints/checkpoint3/aggregate_build.txt` | addition | 40 | `adf17e507983f601d09d4a95a0925646c76e89af65f7a62813ae352e4a27afca` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/checkpoints/checkpoint3/all_types.txt` | addition | 113377 | `314e7c286c0bf4d14a8c3067b8155a8814607e92bdab7ce5878b9c65f27052a1` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/checkpoints/checkpoint3/declarations.json` | addition | 35024 | `4a4011a20f1ff53bf635de8a32c5e6cae8398445478e366381d3c56af5c0c29d` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/checkpoints/checkpoint3/kernel.txt` | addition | 219126 | `306a91f122a3267dcd51d88f8823074ca9237d62b27f367c0cea7e5828e80fdc` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/checkpoints/checkpoint3/lake_build.txt` | addition | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/checkpoints/checkpoint3/named_types.txt` | addition | 81949 | `279a7a679e55f66a1afcb38dcab5392261ae644d6bfae2a9c11fa8a44950ccba` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/checkpoints/checkpoint3/summary.json` | addition | 1371 | `1d7d586d8614749e780d3fe43e91a4c6e770e2e209aa866b2e0e9fac23ebf991` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/checkpoints/checkpoint4/AllChecks.lean` | addition | 23366 | `ef5a45aadf8fa76550d97e1d8d3711e492240cca329a1997a442f50be27919f2` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/checkpoints/checkpoint4/NamedChecks.lean` | addition | 17237 | `bf1c85500c09b485fa7743feab353087dc33c1773d08234a9df73b44ac7da054` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/checkpoints/checkpoint4/aggregate_build.txt` | addition | 40 | `55f882b1e6b17ec30ac178ff432d98f806d7cb0c90fb85129615f48b41e76fff` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/checkpoints/checkpoint4/all_types.txt` | addition | 162081 | `2643e628dc38e3c9a64525f9c47da24ce0e0938e6ae12930e716de08330e9db1` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/checkpoints/checkpoint4/declarations.json` | addition | 50688 | `1ceacb6e3fa0e0f372b6d4a2131725a7165706e730793ccf617754f789982c44` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/checkpoints/checkpoint4/kernel.txt` | addition | 231880 | `a221c207bf0ad938f7f1be598be955e252f1078f31bf5e6c5cd8c9fe8dee40f2` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/checkpoints/checkpoint4/lake_build.txt` | addition | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/checkpoints/checkpoint4/named_types.txt` | addition | 124581 | `8f6c85e91842f14b4acc2d55ad0f14aec06447ea432f16f14741a35f6c968084` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/checkpoints/checkpoint4/summary.json` | addition | 1533 | `66336bcb90795b3d3904692b5fcb6451492a3520154ee27dcd67bcdee5c8053f` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/checkpoints/checkpoint4_final/AllChecks.lean` | addition | 23242 | `5245cb113809be7243104653007ecbb96fc01f5cb9f045395642278ff060ce4f` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/checkpoints/checkpoint4_final/NamedChecks.lean` | addition | 17237 | `bf1c85500c09b485fa7743feab353087dc33c1773d08234a9df73b44ac7da054` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/checkpoints/checkpoint4_final/aggregate_build.txt` | addition | 40 | `55f882b1e6b17ec30ac178ff432d98f806d7cb0c90fb85129615f48b41e76fff` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/checkpoints/checkpoint4_final/all_types.txt` | addition | 161719 | `aa400428c7b546bb79e27aeea45768c81019c0c06c48009b8e085f8d6bcfc868` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/checkpoints/checkpoint4_final/declarations.json` | addition | 50688 | `79db1130bbbcce778dfd0f6ec7f796398b9848176a3ed6619cdc90ce31da54e1` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/checkpoints/checkpoint4_final/kernel.txt` | addition | 231599 | `3c26196c5eaa68d787df51a01cde68b6f023f9ae3d3440ba072cc61199741b1d` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/checkpoints/checkpoint4_final/lake_build.txt` | addition | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/checkpoints/checkpoint4_final/named_types.txt` | addition | 124581 | `8f6c85e91842f14b4acc2d55ad0f14aec06447ea432f16f14741a35f6c968084` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/checkpoints/checkpoint4_final/summary.json` | addition | 1533 | `aa88c9956e7da74b86129597681e089f62f682f8f7629bdc63a6c08846b843e1` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/completion_checks.json` | addition | 15369 | `0a65097b7f6caaa721f38ab79ea65158977bd646c157d005f62591b798d8d5a8` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/diagnostics/initial_namespace_audit/D5b3_declaration_statements.txt` | addition | 69921 | `722a0350712125ec82bc59372f59c8f10331a7ef4411ff424fdd8b76a2230b14` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/diagnostics/initial_namespace_audit/D5b3_declarations.json` | addition | 26796 | `791f5aa3d74b60c9705400e013bce510a30552b6da59c1366e009075c5733dc0` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/diagnostics/initial_namespace_audit/D5b3_theorem_statements.txt` | addition | 56094 | `675166fc4b3f4a3331ea5a432b1f8a46d303f808661439bb999b09e754a506b6` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/diagnostics/initial_namespace_audit/Phase3StatementChecks.lean` | addition | 17238 | `a1cf837d629874f71a11c6855dffe7ed0c966fc61599ff6284b34dd696a5fa57` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/diagnostics/initial_namespace_audit/Phase3StatementChecks.txt` | addition | 124581 | `8f6c85e91842f14b4acc2d55ad0f14aec06447ea432f16f14741a35f6c968084` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/diagnostics/initial_namespace_audit/combined_kernel_audit.txt` | addition | 231880 | `a221c207bf0ad938f7f1be598be955e252f1078f31bf5e6c5cd8c9fe8dee40f2` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/diagnostics/initial_namespace_audit/compile_All.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/diagnostics/initial_namespace_audit/compile_InteractionBlocks.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/diagnostics/initial_namespace_audit/compile_InteractionBlocksExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/diagnostics/initial_namespace_audit/compile_LocalIncidence.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/diagnostics/initial_namespace_audit/compile_LocalIncidenceExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/diagnostics/initial_namespace_audit/compile_RoutingHypergraph.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/diagnostics/initial_namespace_audit/compile_RoutingHypergraphExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/diagnostics/initial_namespace_audit/lake_build.txt` | addition | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/diagnostics/initial_namespace_audit/lake_version.txt` | addition | 53 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/diagnostics/initial_namespace_audit/lean_version.txt` | addition | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/diagnostics/initial_namespace_audit/phase3_build.txt` | addition | 40 | `55f882b1e6b17ec30ac178ff432d98f806d7cb0c90fb85129615f48b41e76fff` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/diagnostics/initial_namespace_audit/phase3_declarations.json` | addition | 50688 | `1ceacb6e3fa0e0f372b6d4a2131725a7165706e730793ccf617754f789982c44` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/diagnostics/initial_namespace_audit/verification_summary.json` | addition | 5479 | `0f01f1899371a7d62896787663579b1c8948b9ddaef90385cbe2cdb27de70f0b` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/D5b3_all_constant_statements.txt` | addition | 96919 | `82f1ba5b3e6c3ca22615e9ca51c6a8f0acdd2160dfbdaff910f0f8b23899d776` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/D5b3_declaration_statements.txt` | addition | 69921 | `722a0350712125ec82bc59372f59c8f10331a7ef4411ff424fdd8b76a2230b14` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/D5b3_declarations.json` | addition | 26796 | `7864f069f0c6fc80e6990be4011529c22d1003ebffa691d4c2c38eade7e6ffed` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/D5b3_generated_constants.json` | addition | 4508 | `bf63cdd5b1c132659c2c67d6a86d300ef879ed7cdd2b9f5e326845ec6735d4db` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/D5b3_kernel_audit.txt` | addition | 23973 | `2ea36aa8d7067ef239d7cb0c930b1be957229a3fd10549fa07864a4c8712cfb0` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/D5b3_theorem_statements.txt` | addition | 56094 | `675166fc4b3f4a3331ea5a432b1f8a46d303f808661439bb999b09e754a506b6` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/Phase3AllConstantChecks.lean` | addition | 23243 | `07c708638b9101c6d9bc16ce799c7aa3289a8bbb5f92c9029b2d2e09a1fe18d6` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/Phase3AllConstantChecks.txt` | addition | 161719 | `aa400428c7b546bb79e27aeea45768c81019c0c06c48009b8e085f8d6bcfc868` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/Phase3StatementChecks.lean` | addition | 17238 | `a1cf837d629874f71a11c6855dffe7ed0c966fc61599ff6284b34dd696a5fa57` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/Phase3StatementChecks.txt` | addition | 124581 | `8f6c85e91842f14b4acc2d55ad0f14aec06447ea432f16f14741a35f6c968084` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/PreservedArchiveStatementChecks.lean` | addition | 39560 | `c155dab2b11aeb6e7c851bec5956a23c40f05d8588e42e27763e634decb5f770` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/PreservedArchiveStatementChecks.txt` | addition | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/PreservedPhase2AllConstantChecks.lean` | addition | 30490 | `35b9313a1601da691c543699462927dfae8ceb78707053762ccb11a0d2fceecc` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/PreservedPhase2AllConstantChecks.txt` | addition | 208152 | `3673e9712dce28fc6ad586678507055e3feb2da682913ae6cd7a0472a5504da7` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/PreservedPhase2StatementChecks.lean` | addition | 25249 | `041fdd1e0c68c9c6d5158d1b59ed9a4d2f488d65945988fa424d131e8e84b195` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/PreservedPhase2StatementChecks.txt` | addition | 181685 | `d333e17ee4b86a785ec5a2a2a4e4673a8096b9df2cc3f735b0b079179670d029` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/ArchiveStatementChecks.lean` | addition | 39603 | `79ce3d27b3855ab980babd71c5373cc62fe16327ca8f4c10e6f08f741035f2d5` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/ArchiveStatementChecks.txt` | addition | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/Phase2AllConstantChecks.lean` | addition | 30533 | `359b609335b73315d8ebde8a7e78baa150c6c7f931f3462f16089fb14723ed4c` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/Phase2AllConstantChecks.txt` | addition | 208152 | `3673e9712dce28fc6ad586678507055e3feb2da682913ae6cd7a0472a5504da7` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/Phase2StatementChecks.lean` | addition | 25292 | `f795f515a62ab38aacf493c105b7428572d8bfb16383f04823174d036fc186cb` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/Phase2StatementChecks.txt` | addition | 181685 | `d333e17ee4b86a785ec5a2a2a4e4673a8096b9df2cc3f735b0b079179670d029` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/aggregate_build.txt` | addition | 40 | `4681a08273185295e24199796e9ac24ff6b51ad79e6303cff0ccd142e5477488` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/archived_build.txt` | addition | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/archived_kernel_audit.txt` | addition | 134964 | `efd742fc8d5eb637230020b10c97e7aaf91aa778d683381bd99aeb418eba68d5` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/archived_milestone_preservation.txt` | addition | 80 | `247e6b0f93a9055ce9a21ee772f7ec2b783013ef105bfc2b9fb029be1ce3d610` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/archived_statement_checks.txt` | addition | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/combined_kernel_audit.txt` | addition | 191333 | `b10c561352ad35436b80a21f251c073c5eef2538344e369d4cd253ade9f390ef` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_AffectedPartition.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_AlternatingGraph.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_Basic.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_BoundingBox.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_BoundingBoxCounterexamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_BoundingBoxExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_BoundingBoxReconstruction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_ComponentCardinality.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_Examples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_ExchangedArcGeometry.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_ExchangedCells.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_FiniteCardinality.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_FiniteCycles.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_GeometricExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_GeometricSkeleton.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_GeometricSupport.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_JoinSplitExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_JoinSplitIdentity.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_Lattice.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_LocalSurgery.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_Matching.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_OrbitCorrespondence.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_All.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_CurrentPermutation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_EntryPorts.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBox.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBoxExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_IntervalGeometry.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_IntervalSupportReconstruction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitch.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitchExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstruction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstructionExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_SegmentPermutation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_SwitchCompatibility.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_SwitchFactorisation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_ReconstructionBijection.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_ReconstructionConnectivity.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_ReconstructionExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_SegmentExtraction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_SegmentGeometry.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_SequentialRepairing.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_SurgeryComputation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_TilingConnectivity.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_TruchetOrientation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_TruchetTiles.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_UnaffectedComponents.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/lake_version.txt` | addition | 53 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/lean_version.txt` | addition | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly/verification_summary.json` | addition | 32193 | `172e55ac9578974b2a2924052bcc5e5c84e89309ba90ef8b52a490337cc025fb` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/archive_readonly_verification.txt` | addition | 2259 | `f92918f6f5fbb7454ce27a22ffdeb4c648738c4e7da0b17c06ca53ad5dad1409` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/combined_kernel_audit.txt` | addition | 231599 | `3c26196c5eaa68d787df51a01cde68b6f023f9ae3d3440ba072cc61199741b1d` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/compile_All.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/compile_InteractionBlocks.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/compile_InteractionBlocksExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/compile_LocalIncidence.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/compile_LocalIncidenceExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/compile_RoutingHypergraph.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/compile_RoutingHypergraphExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/lake_build.txt` | addition | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/lake_version.txt` | addition | 53 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/lean_version.txt` | addition | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/output_hashes.json` | addition | 11805 | `e4bc246babbaa3f028022ffa129b5d9c57cea27c577b39a94a5e329c544245e4` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/phase3_build.txt` | addition | 40 | `55f882b1e6b17ec30ac178ff432d98f806d7cb0c90fb85129615f48b41e76fff` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/phase3_declarations.json` | addition | 50688 | `79db1130bbbcce778dfd0f6ec7f796398b9848176a3ed6619cdc90ce31da54e1` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/phase3_generated_constants.json` | addition | 5696 | `2c3ca9a8b3e95cf0b2c2670265665ce89df040f50bccf76690ac3968744dfd61` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/phase3_kernel_audit.txt` | addition | 40266 | `5255319525709e1f1775d5e3b9d6d8a2fd33d5caf92ca4df78072278ea185b34` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/physical_example_results.json` | addition | 25155 | `8a2c243740c88fac63053b3833e8aa77d5882543fe46d2883f5b3239eca05546` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/preservation_results.json` | addition | 1502 | `0f8f466f35cc8470c7be47dc8d40bf12c69f6407b713af12b5693021fb9759e6` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/verification_summary.json` | addition | 10146 | `e2bb485d55147658e546f694e9e91fc5a7b22b512e9615f79fae95a5690b6652` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/final/whitespace_checks.json` | addition | 495 | `014f33967dc036f73b968a67dd448d46c1da2798bf477184ebeb5ce65b189bf5` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_evidence/preservation_manifest.json` | addition | 459697 | `3f6064f23c8c6d25cd656f625584228e8ca3f443db877c0b4438b0f2ab2ba7ed` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b3_report.md` | addition | 97315 | `df6ac11f0c656e1539295960283d9427d18e7dd989e8eea4277db8fcbf8b1476` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4a_gamma_star_specification.md` | addition | 53260 | `4ada018ad3920c8c992cf38cd996e78ae02b1e1d7290fadae0b3db98cb90bb7f` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4a_implementation_plan.md` | addition | 32612 | `d4d1788346dc706a02cec5f100f973b2a4e149e1522d65e5a5d49391932068eb` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/checkpoints/G2_restriction_before_quotient.json` | addition | 351 | `df5b22258263bed964da9ac1a8caa1957a2ad46ff0478219311120cd0811338b` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/checkpoints/G2_restriction_before_quotient.lean` | addition | 6796 | `f1861e79292dd791afbf4256dbbb607ddbd0b0714885ef665ecf9b5f880ed758` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/completion_checks.json` | addition | 57799 | `f6ddd1d506706c1322b11ef42a485b5a337f7ff5c00d3ee1f47197a8e4d14260` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/D5b4b_all_constant_statements.txt` | addition | 259255 | `542255e3a40f24d1bd250f004dcd6474ae536239f6d418456e6c473d02484674` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/D5b4b_declaration_statements.txt` | addition | 202936 | `413754cb90fa9e66e6fb3fd40e03f0119fc423d4ae6abd72d56acd0d83c8e263` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/D5b4b_declarations.json` | addition | 75467 | `611f56af0abe6cf800f6ece6374e3e45de80ab7951d41c4f2daa6bdaa2c5d587` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/D5b4b_generated_constants.json` | addition | 7357 | `725516834af4d3a16d672dc8ffa338eb4212f2f26c6a77a07424ffb48471fb0c` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/D5b4b_kernel_audit.txt` | addition | 62169 | `4225fecd3dc4791a195c4da2900b192e1a4733b269545be549e9deac37514ce4` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/D5b4b_theorem_statements.txt` | addition | 157010 | `f6cea8f046d3b7846f8725499b98e1034ef904dc26f2e3f53571db7c0d4b09b7` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/Phase3AllConstantChecks.txt` | addition | 420974 | `c3ebf3ed436e5edb1f880af5a47c889344c57919d44c677f94c39346ac3d12a4` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/Phase3StatementChecks.txt` | addition | 327517 | `0c070313cfa22d6519575f8f870dd20feafeb8f9ed43bbe75495c1b5c428d33b` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/PreservedArchiveStatementChecks.txt` | addition | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/PreservedPhase2AllConstantChecks.txt` | addition | 208152 | `3673e9712dce28fc6ad586678507055e3feb2da682913ae6cd7a0472a5504da7` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/PreservedPhase2StatementChecks.txt` | addition | 181685 | `d333e17ee4b86a785ec5a2a2a4e4673a8096b9df2cc3f735b0b079179670d029` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/ArchiveStatementChecks.lean` | addition | 39603 | `79ce3d27b3855ab980babd71c5373cc62fe16327ca8f4c10e6f08f741035f2d5` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/ArchiveStatementChecks.txt` | addition | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/Phase2AllConstantChecks.lean` | addition | 30533 | `359b609335b73315d8ebde8a7e78baa150c6c7f931f3462f16089fb14723ed4c` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/Phase2AllConstantChecks.txt` | addition | 208152 | `3673e9712dce28fc6ad586678507055e3feb2da682913ae6cd7a0472a5504da7` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/Phase2StatementChecks.lean` | addition | 25292 | `f795f515a62ab38aacf493c105b7428572d8bfb16383f04823174d036fc186cb` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/Phase2StatementChecks.txt` | addition | 181685 | `d333e17ee4b86a785ec5a2a2a4e4673a8096b9df2cc3f735b0b079179670d029` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/aggregate_build.txt` | addition | 40 | `4681a08273185295e24199796e9ac24ff6b51ad79e6303cff0ccd142e5477488` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/archived_build.txt` | addition | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/archived_kernel_audit.txt` | addition | 134964 | `efd742fc8d5eb637230020b10c97e7aaf91aa778d683381bd99aeb418eba68d5` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/archived_milestone_preservation.txt` | addition | 80 | `247e6b0f93a9055ce9a21ee772f7ec2b783013ef105bfc2b9fb029be1ce3d610` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/archived_statement_checks.txt` | addition | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/combined_kernel_audit.txt` | addition | 191333 | `b10c561352ad35436b80a21f251c073c5eef2538344e369d4cd253ade9f390ef` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_AffectedPartition.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_AlternatingGraph.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_Basic.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_BoundingBox.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_BoundingBoxCounterexamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_BoundingBoxExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_BoundingBoxReconstruction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_ComponentCardinality.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_Examples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_ExchangedArcGeometry.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_ExchangedCells.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_FiniteCardinality.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_FiniteCycles.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_GeometricExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_GeometricSkeleton.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_GeometricSupport.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_JoinSplitExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_JoinSplitIdentity.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_Lattice.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_LocalSurgery.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_Matching.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_OrbitCorrespondence.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_All.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_CurrentPermutation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_EntryPorts.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBox.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBoxExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_IntervalGeometry.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_IntervalSupportReconstruction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitch.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitchExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstruction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstructionExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_SegmentPermutation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_SwitchCompatibility.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_SwitchFactorisation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_ReconstructionBijection.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_ReconstructionConnectivity.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_ReconstructionExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_SegmentExtraction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_SegmentGeometry.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_SequentialRepairing.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_SurgeryComputation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_TilingConnectivity.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_TruchetOrientation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_TruchetTiles.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_UnaffectedComponents.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/lake_version.txt` | addition | 53 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/lean_version.txt` | addition | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly/verification_summary.json` | addition | 32201 | `cff510e1ef3c26ff0e02b21e59cc825dd63707cfb8209e14ee83f8fb85666d36` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/archive_readonly_verification.txt` | addition | 2259 | `f92918f6f5fbb7454ce27a22ffdeb4c648738c4e7da0b17c06ca53ad5dad1409` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/authorised_update_results.json` | addition | 440 | `4e995bfa5aa480b613396fe106181c97f7b1e79e275da0711ded7fd9fba2370a` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/combined_kernel_audit.txt` | addition | 293768 | `c3b271bde57266e925de25cc58ca18b4c6425cc0a9a1ed82dea84f4eb3f755e3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/compile_All.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/compile_CompanionHypergraph.txt` | addition | 698 | `90f773cc39e3500d66e8c9bfa73f7c4d7975fd65d54c6ff53f584bef5565b9cf` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/compile_CompanionIncidence.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/compile_GammaPhysicalExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/compile_GammaPieces.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/compile_GammaStar.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/compile_GammaStarExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/compile_InteractionBlocks.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/compile_InteractionBlocksExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/compile_LocalIncidence.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/compile_LocalIncidenceExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/compile_RoutingHypergraph.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/compile_RoutingHypergraphExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/lake_build.txt` | addition | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/lake_version.txt` | addition | 53 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/lean_version.txt` | addition | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/output_hashes.json` | addition | 12357 | `531d903346690c169cc408104a69427116c7f1891b755da952c4fa419ab0ceb0` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/phase3_build.txt` | addition | 798 | `d6be4570733b27825041d238a3a7ca410f90819ea405eff67198b833bb79e5e9` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/phase3_declarations.json` | addition | 126152 | `315a49032bc21d36969daca34d268a3ac62775a34f1d49ddbb87009f3cb76801` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/phase3_kernel_audit.txt` | addition | 102435 | `d285b011f02b984ec917dc68d357ddb267e4271a223de477986e584ac4b89da5` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/physical_example_results.json` | addition | 112213 | `cdca1b8a9cad6818a4f44262600903b878b56e6cee7825ddad0f91ba7553bc7c` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/probes/Phase3AllConstantChecks.lean` | addition | 56776 | `5f0d1c14e08a6f1c96a09cfb9db6d4b760ae6c63793a7e4bbc1e4b13edbe59c1` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/probes/Phase3StatementChecks.lean` | addition | 43039 | `548b9c082d7609b30c80d7567d5483afb815d55f524f066cf8ed69fb064f8c03` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/probes/PreservedArchiveStatementChecks.lean` | addition | 39560 | `c155dab2b11aeb6e7c851bec5956a23c40f05d8588e42e27763e634decb5f770` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/probes/PreservedPhase2AllConstantChecks.lean` | addition | 30490 | `35b9313a1601da691c543699462927dfae8ceb78707053762ccb11a0d2fceecc` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/probes/PreservedPhase2StatementChecks.lean` | addition | 25249 | `041fdd1e0c68c9c6d5158d1b59ed9a4d2f488d65945988fa424d131e8e84b195` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/verification_summary.json` | addition | 11678 | `cffb5e86e501a26463ca9433d06443d1ed8b455a651cff9d36920fa117be3838` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/final/whitespace_checks.json` | addition | 782 | `80a31dcb807897a1940c42653d6866d1700afa60805f4ebb4a22c12732ecadd0` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/D5b4b_all_constant_statements.txt` | addition | 22103 | `b3e5db3964ab6442464d8a4983302c5f7b248243a16acdeb7480b77cd4610357` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/D5b4b_declaration_statements.txt` | addition | 20753 | `878ec17ab92c54109e4356619a3c5c97128834550c0a621a1f47fa97d73854cf` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/D5b4b_declarations.json` | addition | 10201 | `411571c83ca6246f5ac3cdf2d3c2464bfc28631380499769a421627a30ddb571` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/D5b4b_generated_constants.json` | addition | 422 | `6598006e26007c41fe52b2ef4d3306be451736362546f8bb4a049b510d862509` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/D5b4b_kernel_audit.txt` | addition | 7408 | `10754a541ec8f95ba008bd9fffd7990f08af0974aa1c4d18d4d737e02219277d` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/D5b4b_theorem_statements.txt` | addition | 17065 | `ace18ee28f60da21630d5a5f9230d3d3069e6a0e4080a74eee53f1b6e38a33d9` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/Phase3AllConstantChecks.txt` | addition | 183822 | `7c7491f077c52cb59dfa5d9affb8533b785b0bd45505f3ed1f4a4fc6bd06c1f9` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/Phase3StatementChecks.txt` | addition | 145334 | `cc12774570e483f802e0302539c2358da766adffa65abed3fb83eab9f2cf66aa` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/PreservedArchiveStatementChecks.txt` | addition | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/PreservedPhase2AllConstantChecks.txt` | addition | 208152 | `3673e9712dce28fc6ad586678507055e3feb2da682913ae6cd7a0472a5504da7` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/PreservedPhase2StatementChecks.txt` | addition | 181685 | `d333e17ee4b86a785ec5a2a2a4e4673a8096b9df2cc3f735b0b079179670d029` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/ArchiveStatementChecks.lean` | addition | 39603 | `79ce3d27b3855ab980babd71c5373cc62fe16327ca8f4c10e6f08f741035f2d5` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/ArchiveStatementChecks.txt` | addition | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/Phase2AllConstantChecks.lean` | addition | 30533 | `359b609335b73315d8ebde8a7e78baa150c6c7f931f3462f16089fb14723ed4c` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/Phase2AllConstantChecks.txt` | addition | 208152 | `3673e9712dce28fc6ad586678507055e3feb2da682913ae6cd7a0472a5504da7` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/Phase2StatementChecks.lean` | addition | 25292 | `f795f515a62ab38aacf493c105b7428572d8bfb16383f04823174d036fc186cb` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/Phase2StatementChecks.txt` | addition | 181685 | `d333e17ee4b86a785ec5a2a2a4e4673a8096b9df2cc3f735b0b079179670d029` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/aggregate_build.txt` | addition | 40 | `4681a08273185295e24199796e9ac24ff6b51ad79e6303cff0ccd142e5477488` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/archived_build.txt` | addition | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/archived_kernel_audit.txt` | addition | 134964 | `efd742fc8d5eb637230020b10c97e7aaf91aa778d683381bd99aeb418eba68d5` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/archived_milestone_preservation.txt` | addition | 80 | `247e6b0f93a9055ce9a21ee772f7ec2b783013ef105bfc2b9fb029be1ce3d610` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/archived_statement_checks.txt` | addition | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/combined_kernel_audit.txt` | addition | 191333 | `b10c561352ad35436b80a21f251c073c5eef2538344e369d4cd253ade9f390ef` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_AffectedPartition.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_AlternatingGraph.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_Basic.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_BoundingBox.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_BoundingBoxCounterexamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_BoundingBoxExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_BoundingBoxReconstruction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_ComponentCardinality.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_Examples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_ExchangedArcGeometry.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_ExchangedCells.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_FiniteCardinality.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_FiniteCycles.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_GeometricExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_GeometricSkeleton.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_GeometricSupport.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_JoinSplitExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_JoinSplitIdentity.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_Lattice.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_LocalSurgery.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_Matching.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_OrbitCorrespondence.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_Phase2_All.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_Phase2_CurrentPermutation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_Phase2_EntryPorts.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBox.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBoxExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_Phase2_IntervalGeometry.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_Phase2_IntervalSupportReconstruction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitch.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitchExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstruction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstructionExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_Phase2_SegmentPermutation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_Phase2_SwitchCompatibility.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_Phase2_SwitchFactorisation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_ReconstructionBijection.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_ReconstructionConnectivity.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_ReconstructionExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_SegmentExtraction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_SegmentGeometry.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_SequentialRepairing.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_SurgeryComputation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_TilingConnectivity.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_TruchetOrientation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_TruchetTiles.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_UnaffectedComponents.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/lake_version.txt` | addition | 53 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/lean_version.txt` | addition | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/verification_summary.json` | addition | 32194 | `a9d24c990cd5ad85f115742539a4a352eeee19259470d7bc45a4d6709fff4702` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/archive_readonly_verification.txt` | addition | 2259 | `f92918f6f5fbb7454ce27a22ffdeb4c648738c4e7da0b17c06ca53ad5dad1409` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/authorised_update_results.json` | addition | 440 | `a2edcd94009b8c0e6034df76f3280a01f8d73dffb795a33584e3d66fb22a7a1a` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/combined_kernel_audit.txt` | addition | 239007 | `5cabfa5f4206cef6b4d49bf3531b52caad1589d64f179db4be4e1d1aaf424225` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/compile_All.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/compile_GammaStar.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/compile_GammaStarExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/compile_InteractionBlocks.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/compile_InteractionBlocksExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/compile_LocalIncidence.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/compile_LocalIncidenceExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/compile_RoutingHypergraph.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/compile_RoutingHypergraphExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/lake_build.txt` | addition | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/lake_version.txt` | addition | 53 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/lean_version.txt` | addition | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/output_hashes.json` | addition | 11944 | `c7efaa5dcca2d4f132f791f09ee45f48658a8d48a835555c3c8723a169025e26` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/phase3_build.txt` | addition | 40 | `c3fc603e6c390064cdcdf2e6e0bf7fa72d8b235fadc284c9ba1bcba5b144ec4e` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/phase3_declarations.json` | addition | 60886 | `655db95e12752bcd74dc423f97eedf78c6fc8af8d856ae342170358bb79df5c0` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/phase3_kernel_audit.txt` | addition | 47674 | `f0c3db64af7cea5e114152a69e31958b8cfb37847ae0c72a4cf8a5809657f735` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/physical_example_results.json` | addition | 9808 | `749d428209a552cb7141faafba02be8ab2fa6382485178d4bb9ce49b89dd7b0e` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/probes/Phase3AllConstantChecks.lean` | addition | 27098 | `f8f8b02deb4327544eaa8b60104c5c3659e772977a41b27cc7e5f7e04c9c2cd6` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/probes/Phase3StatementChecks.lean` | addition | 20653 | `4c23f096bb1f3dee7724d81a7a52a0b48a6aa27c321cf60db054336283f764a0` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/probes/PreservedArchiveStatementChecks.lean` | addition | 39560 | `c155dab2b11aeb6e7c851bec5956a23c40f05d8588e42e27763e634decb5f770` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/probes/PreservedPhase2AllConstantChecks.lean` | addition | 30490 | `35b9313a1601da691c543699462927dfae8ceb78707053762ccb11a0d2fceecc` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/probes/PreservedPhase2StatementChecks.lean` | addition | 25249 | `041fdd1e0c68c9c6d5158d1b59ed9a4d2f488d65945988fa424d131e8e84b195` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/verification_summary.json` | addition | 9681 | `64aaaadf75c7e57b8f1a3fe8c3bd4ab388edc5075ea45f1f8663d3b0ff0a42b8` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G1/whitespace_checks.json` | addition | 585 | `eec80c2ce3742d7e621a941fadfd1287e87b25b9dc94198b8919ddf257f32b48` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/D5b4b_all_constant_statements.txt` | addition | 65866 | `2fc8a55a12e11738413fa4799cdf8631fd796ba2530d68b45a69f62952b29c29` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/D5b4b_declaration_statements.txt` | addition | 55311 | `0a44913f8b805fbc58132a8843d7cb7070475a1cb974b0aca2aa2fd8f1698f9d` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/D5b4b_declarations.json` | addition | 24897 | `99d710c6828d241f42b6657f8766099ad7f639e736119d69b795122a20a6f4ae` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/D5b4b_generated_constants.json` | addition | 1721 | `ec7e6108d2a06a0d67666e5e30844c996d22449cff13edcfa8b315eb22190b6d` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/D5b4b_kernel_audit.txt` | addition | 19692 | `066dad2bba7a178813c83b12b58102ded2a104ec07d94e40eea72373bc2f3103` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/D5b4b_theorem_statements.txt` | addition | 44834 | `77bed70af0b9f7d6b6a20efa989f74d6a553f40a09607a3febb8d3127f1b2f0c` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/Phase3AllConstantChecks.txt` | addition | 227585 | `f2b4ed833c7b6c85196535df3576899666fafe2a95e432a17f578d58b75162a0` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/Phase3StatementChecks.txt` | addition | 179892 | `1a3d4d4927d581ef9957d611394faaeb5f218250603dedb10b562edfe838b170` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/PreservedArchiveStatementChecks.txt` | addition | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/PreservedPhase2AllConstantChecks.txt` | addition | 208152 | `3673e9712dce28fc6ad586678507055e3feb2da682913ae6cd7a0472a5504da7` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/PreservedPhase2StatementChecks.txt` | addition | 181685 | `d333e17ee4b86a785ec5a2a2a4e4673a8096b9df2cc3f735b0b079179670d029` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/ArchiveStatementChecks.lean` | addition | 39603 | `79ce3d27b3855ab980babd71c5373cc62fe16327ca8f4c10e6f08f741035f2d5` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/ArchiveStatementChecks.txt` | addition | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/Phase2AllConstantChecks.lean` | addition | 30533 | `359b609335b73315d8ebde8a7e78baa150c6c7f931f3462f16089fb14723ed4c` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/Phase2AllConstantChecks.txt` | addition | 208152 | `3673e9712dce28fc6ad586678507055e3feb2da682913ae6cd7a0472a5504da7` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/Phase2StatementChecks.lean` | addition | 25292 | `f795f515a62ab38aacf493c105b7428572d8bfb16383f04823174d036fc186cb` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/Phase2StatementChecks.txt` | addition | 181685 | `d333e17ee4b86a785ec5a2a2a4e4673a8096b9df2cc3f735b0b079179670d029` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/aggregate_build.txt` | addition | 40 | `4681a08273185295e24199796e9ac24ff6b51ad79e6303cff0ccd142e5477488` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/archived_build.txt` | addition | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/archived_kernel_audit.txt` | addition | 134964 | `efd742fc8d5eb637230020b10c97e7aaf91aa778d683381bd99aeb418eba68d5` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/archived_milestone_preservation.txt` | addition | 80 | `247e6b0f93a9055ce9a21ee772f7ec2b783013ef105bfc2b9fb029be1ce3d610` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/archived_statement_checks.txt` | addition | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/combined_kernel_audit.txt` | addition | 191333 | `b10c561352ad35436b80a21f251c073c5eef2538344e369d4cd253ade9f390ef` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_AffectedPartition.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_AlternatingGraph.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_Basic.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_BoundingBox.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_BoundingBoxCounterexamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_BoundingBoxExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_BoundingBoxReconstruction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_ComponentCardinality.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_Examples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_ExchangedArcGeometry.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_ExchangedCells.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_FiniteCardinality.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_FiniteCycles.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_GeometricExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_GeometricSkeleton.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_GeometricSupport.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_JoinSplitExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_JoinSplitIdentity.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_Lattice.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_LocalSurgery.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_Matching.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_OrbitCorrespondence.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_Phase2_All.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_Phase2_CurrentPermutation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_Phase2_EntryPorts.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBox.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBoxExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_Phase2_IntervalGeometry.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_Phase2_IntervalSupportReconstruction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitch.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitchExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstruction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstructionExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_Phase2_SegmentPermutation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_Phase2_SwitchCompatibility.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_Phase2_SwitchFactorisation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_ReconstructionBijection.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_ReconstructionConnectivity.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_ReconstructionExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_SegmentExtraction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_SegmentGeometry.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_SequentialRepairing.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_SurgeryComputation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_TilingConnectivity.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_TruchetOrientation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_TruchetTiles.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_UnaffectedComponents.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/lake_version.txt` | addition | 53 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/lean_version.txt` | addition | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/verification_summary.json` | addition | 32193 | `93f7ccb9232aff3643ae871426ad1a776ea1776612bdc93d41facf8659fcf040` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/archive_readonly_verification.txt` | addition | 2259 | `f92918f6f5fbb7454ce27a22ffdeb4c648738c4e7da0b17c06ca53ad5dad1409` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/authorised_update_results.json` | addition | 440 | `c0a753b190bdbe7d2cf2c7177db89e6b1dd7cc32f650f481cc4d374ec4d23674` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/combined_kernel_audit.txt` | addition | 251291 | `619dbfda3326f21bd1a862424b1b470b11b3334511b49324b23e318ef697a401` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/compile_All.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/compile_GammaPieces.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/compile_GammaStar.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/compile_GammaStarExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/compile_InteractionBlocks.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/compile_InteractionBlocksExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/compile_LocalIncidence.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/compile_LocalIncidenceExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/compile_RoutingHypergraph.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/compile_RoutingHypergraphExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/lake_build.txt` | addition | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/lake_version.txt` | addition | 53 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/lean_version.txt` | addition | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/output_hashes.json` | addition | 12041 | `fa35674d96eb35c224d129dc1cf5c205b8f52ec983158eee89abb470ae8e0e51` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/phase3_build.txt` | addition | 40 | `0fce8595cce7f5de4b7c1ffc220272f194f50d38835c53776fbb9924030357ec` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/phase3_declarations.json` | addition | 75582 | `92051752febaecf16a41f160323bac871837b1e2bc757cd37aaac93deb427dd7` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/phase3_kernel_audit.txt` | addition | 59958 | `17fba0c1d1f988ed88205c1aafedd769f4c222801ce91b2ea771f61c5e3fddd0` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/physical_example_results.json` | addition | 17681 | `dc90625a080a300ebf70821d99fe8eb407e67efb929da665231c65bc52fc5a79` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/probes/Phase3AllConstantChecks.lean` | addition | 33392 | `286c85fed07185e2641e6a4bd930deca844b262a07cf13559dc4be0ee7d53a15` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/probes/Phase3StatementChecks.lean` | addition | 25576 | `25beb5d617c6753d1a3b9d4d0d99494818405125e4a6fee9f6d244c6d1ff1914` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/probes/PreservedArchiveStatementChecks.lean` | addition | 39560 | `c155dab2b11aeb6e7c851bec5956a23c40f05d8588e42e27763e634decb5f770` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/probes/PreservedPhase2AllConstantChecks.lean` | addition | 30490 | `35b9313a1601da691c543699462927dfae8ceb78707053762ccb11a0d2fceecc` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/probes/PreservedPhase2StatementChecks.lean` | addition | 25249 | `041fdd1e0c68c9c6d5158d1b59ed9a4d2f488d65945988fa424d131e8e84b195` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/verification_summary.json` | addition | 10193 | `9ed3e2f088e642f2545cd2564d913341887fe692c666c261a9bedd22c078b2bb` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G2/whitespace_checks.json` | addition | 628 | `4b232213882449ccfda4f8bbbcfffa186ec2e184980b28141352e9210f334679` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/D5b4b_all_constant_statements.txt` | addition | 147810 | `2bbe1b5eba9847c3427a6911d478749e67f1a681e06e0fafffeee88eabb207ed` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/D5b4b_declaration_statements.txt` | addition | 124996 | `d8ed4a80bb6453b45260d70ad8719a7245fb638700e1b75218636fe836b62002` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/D5b4b_declarations.json` | addition | 50838 | `0add40e4fd44bcfaeb69270ea61d71ee679a78bae7c3bb645eb1d43c7af40deb` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/D5b4b_generated_constants.json` | addition | 3900 | `52c00e8507f429f1515722e0e3f7717c609cbf22392a4a41f685b53527b8f468` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/D5b4b_kernel_audit.txt` | addition | 39721 | `5dbc4519ec4085d178691b2b1bc7e25a5c5732c5c6b4574090942e2a708e18a2` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/D5b4b_theorem_statements.txt` | addition | 99591 | `7d0b866db439e983504314bcb7ab3348ac66c454c56960518f8baf015cae8ff7` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/Phase3AllConstantChecks.txt` | addition | 309529 | `8a46a2beb48d129b77898bdb25e61b04662e18622f00fb2a083c54e0d3205391` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/Phase3StatementChecks.txt` | addition | 249577 | `72d598ae41b50fb39a1d480edd30bb8ab4182268afd4927b3115e0c07c5b02d4` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/PreservedArchiveStatementChecks.txt` | addition | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/PreservedPhase2AllConstantChecks.txt` | addition | 208152 | `3673e9712dce28fc6ad586678507055e3feb2da682913ae6cd7a0472a5504da7` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/PreservedPhase2StatementChecks.txt` | addition | 181685 | `d333e17ee4b86a785ec5a2a2a4e4673a8096b9df2cc3f735b0b079179670d029` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/ArchiveStatementChecks.lean` | addition | 39603 | `79ce3d27b3855ab980babd71c5373cc62fe16327ca8f4c10e6f08f741035f2d5` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/ArchiveStatementChecks.txt` | addition | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/Phase2AllConstantChecks.lean` | addition | 30533 | `359b609335b73315d8ebde8a7e78baa150c6c7f931f3462f16089fb14723ed4c` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/Phase2AllConstantChecks.txt` | addition | 208152 | `3673e9712dce28fc6ad586678507055e3feb2da682913ae6cd7a0472a5504da7` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/Phase2StatementChecks.lean` | addition | 25292 | `f795f515a62ab38aacf493c105b7428572d8bfb16383f04823174d036fc186cb` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/Phase2StatementChecks.txt` | addition | 181685 | `d333e17ee4b86a785ec5a2a2a4e4673a8096b9df2cc3f735b0b079179670d029` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/aggregate_build.txt` | addition | 40 | `4681a08273185295e24199796e9ac24ff6b51ad79e6303cff0ccd142e5477488` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/archived_build.txt` | addition | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/archived_kernel_audit.txt` | addition | 134964 | `efd742fc8d5eb637230020b10c97e7aaf91aa778d683381bd99aeb418eba68d5` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/archived_milestone_preservation.txt` | addition | 80 | `247e6b0f93a9055ce9a21ee772f7ec2b783013ef105bfc2b9fb029be1ce3d610` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/archived_statement_checks.txt` | addition | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/combined_kernel_audit.txt` | addition | 191333 | `b10c561352ad35436b80a21f251c073c5eef2538344e369d4cd253ade9f390ef` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_AffectedPartition.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_AlternatingGraph.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_Basic.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_BoundingBox.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_BoundingBoxCounterexamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_BoundingBoxExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_BoundingBoxReconstruction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_ComponentCardinality.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_Examples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_ExchangedArcGeometry.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_ExchangedCells.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_FiniteCardinality.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_FiniteCycles.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_GeometricExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_GeometricSkeleton.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_GeometricSupport.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_JoinSplitExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_JoinSplitIdentity.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_Lattice.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_LocalSurgery.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_Matching.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_OrbitCorrespondence.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_Phase2_All.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_Phase2_CurrentPermutation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_Phase2_EntryPorts.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBox.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBoxExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_Phase2_IntervalGeometry.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_Phase2_IntervalSupportReconstruction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitch.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitchExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstruction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstructionExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_Phase2_SegmentPermutation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_Phase2_SwitchCompatibility.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_Phase2_SwitchFactorisation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_ReconstructionBijection.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_ReconstructionConnectivity.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_ReconstructionExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_SegmentExtraction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_SegmentGeometry.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_SequentialRepairing.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_SurgeryComputation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_TilingConnectivity.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_TruchetOrientation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_TruchetTiles.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_UnaffectedComponents.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/lake_version.txt` | addition | 53 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/lean_version.txt` | addition | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/verification_summary.json` | addition | 32193 | `40f02de7424974a602f2a864147b99bfca1e5c4efb20f945afcb612f2b9fd80c` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/archive_readonly_verification.txt` | addition | 2259 | `f92918f6f5fbb7454ce27a22ffdeb4c648738c4e7da0b17c06ca53ad5dad1409` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/authorised_update_results.json` | addition | 440 | `d1cb866abe11dfa92988d355a4a44aedcd4ba8c8cb89c26e218b58c3c946fa17` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/combined_kernel_audit.txt` | addition | 271320 | `ba337f462a13b65736f853b1dcfa7bf3a39f5d4ced05ee88384a7d91ec82f44c` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/compile_All.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/compile_CompanionIncidence.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/compile_GammaPhysicalExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/compile_GammaPieces.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/compile_GammaStar.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/compile_GammaStarExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/compile_InteractionBlocks.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/compile_InteractionBlocksExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/compile_LocalIncidence.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/compile_LocalIncidenceExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/compile_RoutingHypergraph.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/compile_RoutingHypergraphExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/lake_build.txt` | addition | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/lake_version.txt` | addition | 53 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/lean_version.txt` | addition | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/output_hashes.json` | addition | 12252 | `39f2b5468d4506ac512cb1787e327e26f9f544fdf5c15de85c8babc3b1d998c2` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/phase3_build.txt` | addition | 40 | `af548ecbf33d32e2cf66d9bb7761e1e5d34cd117f96cdfd9432451343dac840e` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/phase3_declarations.json` | addition | 101523 | `88e7c6adefefa47479c78b82f47203d6512f6d11572a1d5ea025ab97dfaffa71` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/phase3_kernel_audit.txt` | addition | 79987 | `68f24c6887bacba62e5db214d467effaa603eed4469ed738a4882ae069b5a737` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/physical_example_results.json` | addition | 65645 | `e5ec3e743114301918250035400b58035b433f221b31e5c9e3b90d8f4d3d19ce` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/probes/Phase3AllConstantChecks.lean` | addition | 45012 | `79f0eebab760e6dddbead2a6ec2b67ff56c0e49d65ea38d4566e6074751dd0b2` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/probes/Phase3StatementChecks.lean` | addition | 34915 | `a761c3cd8f5901933e129fc4a6b2bc3de98d481cd44f7c7c46db4a863512bcd1` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/probes/PreservedArchiveStatementChecks.lean` | addition | 39560 | `c155dab2b11aeb6e7c851bec5956a23c40f05d8588e42e27763e634decb5f770` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/probes/PreservedPhase2AllConstantChecks.lean` | addition | 30490 | `35b9313a1601da691c543699462927dfae8ceb78707053762ccb11a0d2fceecc` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/probes/PreservedPhase2StatementChecks.lean` | addition | 25249 | `041fdd1e0c68c9c6d5158d1b59ed9a4d2f488d65945988fa424d131e8e84b195` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/verification_summary.json` | addition | 11193 | `187ad55ca98832b50f15c8114f1f34524286f3f28293168b842d96468904a5e2` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G3/whitespace_checks.json` | addition | 731 | `3a3f2aa0d856cbf556d903e4201035ebac1e360b9e01bf229504a13cf8028f3c` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/D5b4b_all_constant_statements.txt` | addition | 200219 | `afb5e4dcf364e8822a8b7c6b68b139f7988f5b3f0da291a98d01fa1f5f7c5496` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/D5b4b_declaration_statements.txt` | addition | 162340 | `7e0a6d03579c00a5d4f2a8c1198db765bb4075bc95aaf5c07217c6ebde25f571` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/D5b4b_declarations.json` | addition | 63478 | `d73299d86b88b5e6cac8b8b61f61bf36c8d7feb161bcfd9cc71a6c61aed323d3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/D5b4b_generated_constants.json` | addition | 5502 | `f988d7fe554e854348a8a9f4083b600d5d03a987d29ab53c13f73e18aace7ce3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/D5b4b_kernel_audit.txt` | addition | 51086 | `d49f9b35a2dbca24599512f548ce66a06b251ac2ab09f8fdd03c84ffff133b93` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/D5b4b_theorem_statements.txt` | addition | 125670 | `72b1db3d9a9c3c0ae65e4b6c720db50f076289b3eb96d9ae1f4d17b15c394538` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/Phase3AllConstantChecks.txt` | addition | 361938 | `d762afcebee1862af4043cccb61f7f453f717ed4b0c75ebb7b01e01cfb36e4de` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/Phase3StatementChecks.txt` | addition | 286921 | `dc24e053e9b03c076e9221e771297d284356ee60db55686828d04659137100f3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/PreservedArchiveStatementChecks.txt` | addition | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/PreservedPhase2AllConstantChecks.txt` | addition | 208152 | `3673e9712dce28fc6ad586678507055e3feb2da682913ae6cd7a0472a5504da7` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/PreservedPhase2StatementChecks.txt` | addition | 181685 | `d333e17ee4b86a785ec5a2a2a4e4673a8096b9df2cc3f735b0b079179670d029` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/ArchiveStatementChecks.lean` | addition | 39603 | `79ce3d27b3855ab980babd71c5373cc62fe16327ca8f4c10e6f08f741035f2d5` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/ArchiveStatementChecks.txt` | addition | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/Phase2AllConstantChecks.lean` | addition | 30533 | `359b609335b73315d8ebde8a7e78baa150c6c7f931f3462f16089fb14723ed4c` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/Phase2AllConstantChecks.txt` | addition | 208152 | `3673e9712dce28fc6ad586678507055e3feb2da682913ae6cd7a0472a5504da7` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/Phase2StatementChecks.lean` | addition | 25292 | `f795f515a62ab38aacf493c105b7428572d8bfb16383f04823174d036fc186cb` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/Phase2StatementChecks.txt` | addition | 181685 | `d333e17ee4b86a785ec5a2a2a4e4673a8096b9df2cc3f735b0b079179670d029` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/aggregate_build.txt` | addition | 40 | `4681a08273185295e24199796e9ac24ff6b51ad79e6303cff0ccd142e5477488` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/archived_build.txt` | addition | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/archived_kernel_audit.txt` | addition | 134964 | `efd742fc8d5eb637230020b10c97e7aaf91aa778d683381bd99aeb418eba68d5` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/archived_milestone_preservation.txt` | addition | 80 | `247e6b0f93a9055ce9a21ee772f7ec2b783013ef105bfc2b9fb029be1ce3d610` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/archived_statement_checks.txt` | addition | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/combined_kernel_audit.txt` | addition | 191333 | `b10c561352ad35436b80a21f251c073c5eef2538344e369d4cd253ade9f390ef` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_AffectedPartition.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_AlternatingGraph.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_Basic.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_BoundingBox.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_BoundingBoxCounterexamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_BoundingBoxExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_BoundingBoxReconstruction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_ComponentCardinality.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_Examples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_ExchangedArcGeometry.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_ExchangedCells.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_FiniteCardinality.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_FiniteCycles.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_GeometricExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_GeometricSkeleton.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_GeometricSupport.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_JoinSplitExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_JoinSplitIdentity.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_Lattice.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_LocalSurgery.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_Matching.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_OrbitCorrespondence.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_Phase2_All.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_Phase2_CurrentPermutation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_Phase2_EntryPorts.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBox.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBoxExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_Phase2_IntervalGeometry.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_Phase2_IntervalSupportReconstruction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitch.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitchExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstruction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstructionExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_Phase2_SegmentPermutation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_Phase2_SwitchCompatibility.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_Phase2_SwitchFactorisation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_ReconstructionBijection.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_ReconstructionConnectivity.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_ReconstructionExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_SegmentExtraction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_SegmentGeometry.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_SequentialRepairing.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_SurgeryComputation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_TilingConnectivity.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_TruchetOrientation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_TruchetTiles.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_UnaffectedComponents.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/lake_version.txt` | addition | 53 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/lean_version.txt` | addition | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/verification_summary.json` | addition | 32191 | `b63cee7cb200eb56cccff2c700e4232d83f564dfb42a7bf049e6176a6ce8c26f` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/archive_readonly_verification.txt` | addition | 2259 | `f92918f6f5fbb7454ce27a22ffdeb4c648738c4e7da0b17c06ca53ad5dad1409` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/authorised_update_results.json` | addition | 440 | `4e995bfa5aa480b613396fe106181c97f7b1e79e275da0711ded7fd9fba2370a` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/combined_kernel_audit.txt` | addition | 282685 | `11de33164dfb7dd0c6a14cac37a0a4d528c97d2a5b6685d45e7f0259ed8b319a` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/compile_All.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/compile_CompanionHypergraph.txt` | addition | 698 | `90f773cc39e3500d66e8c9bfa73f7c4d7975fd65d54c6ff53f584bef5565b9cf` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/compile_CompanionIncidence.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/compile_GammaPhysicalExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/compile_GammaPieces.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/compile_GammaStar.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/compile_GammaStarExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/compile_InteractionBlocks.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/compile_InteractionBlocksExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/compile_LocalIncidence.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/compile_LocalIncidenceExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/compile_RoutingHypergraph.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/compile_RoutingHypergraphExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/lake_build.txt` | addition | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/lake_version.txt` | addition | 53 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/lean_version.txt` | addition | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/output_hashes.json` | addition | 12357 | `cc5779ab2160059ffe0b098033439802f0ae36e4aef192d16aa3e2ec34157406` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/phase3_build.txt` | addition | 798 | `d6be4570733b27825041d238a3a7ca410f90819ea405eff67198b833bb79e5e9` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/phase3_declarations.json` | addition | 114163 | `220da0cbe17880bd3c81c52c1860d9e1c1d7dd8ee3983adad5b498d64f579ec3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/phase3_kernel_audit.txt` | addition | 91352 | `3b9795847016fc6e10f228f112ce8de09510cd750747db4fb7f9398885d24943` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/physical_example_results.json` | addition | 74374 | `e4eb75c22b0f10a2d1776868acdce3644f360c0e5ed8f0ee53de184c0df367f6` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/probes/Phase3AllConstantChecks.lean` | addition | 50836 | `d3a1754b2af8f24fbc4c2455c8908ccc84fb1e2a4b8ac8bbf4c0f3e64994767c` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/probes/Phase3StatementChecks.lean` | addition | 39047 | `4e496970c47cb81d2c3c9994eac2b0afd4f86d492addfd545b399b851aef69ff` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/probes/PreservedArchiveStatementChecks.lean` | addition | 39560 | `c155dab2b11aeb6e7c851bec5956a23c40f05d8588e42e27763e634decb5f770` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/probes/PreservedPhase2AllConstantChecks.lean` | addition | 30490 | `35b9313a1601da691c543699462927dfae8ceb78707053762ccb11a0d2fceecc` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/probes/PreservedPhase2StatementChecks.lean` | addition | 25249 | `041fdd1e0c68c9c6d5158d1b59ed9a4d2f488d65945988fa424d131e8e84b195` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/verification_summary.json` | addition | 11697 | `b7b6f2c9df803e5ace9aaa860a9cc0ae1fbfb5b6cc10c14c673ddc43f712d4a4` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G4/whitespace_checks.json` | addition | 782 | `80a31dcb807897a1940c42653d6866d1700afa60805f4ebb4a22c12732ecadd0` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/D5b4b_all_constant_statements.txt` | addition | 259255 | `542255e3a40f24d1bd250f004dcd6474ae536239f6d418456e6c473d02484674` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/D5b4b_declaration_statements.txt` | addition | 202936 | `413754cb90fa9e66e6fb3fd40e03f0119fc423d4ae6abd72d56acd0d83c8e263` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/D5b4b_declarations.json` | addition | 75467 | `611f56af0abe6cf800f6ece6374e3e45de80ab7951d41c4f2daa6bdaa2c5d587` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/D5b4b_generated_constants.json` | addition | 7357 | `725516834af4d3a16d672dc8ffa338eb4212f2f26c6a77a07424ffb48471fb0c` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/D5b4b_kernel_audit.txt` | addition | 62169 | `4225fecd3dc4791a195c4da2900b192e1a4733b269545be549e9deac37514ce4` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/D5b4b_theorem_statements.txt` | addition | 157010 | `f6cea8f046d3b7846f8725499b98e1034ef904dc26f2e3f53571db7c0d4b09b7` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/Phase3AllConstantChecks.txt` | addition | 420974 | `c3ebf3ed436e5edb1f880af5a47c889344c57919d44c677f94c39346ac3d12a4` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/Phase3StatementChecks.txt` | addition | 327517 | `0c070313cfa22d6519575f8f870dd20feafeb8f9ed43bbe75495c1b5c428d33b` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/PreservedArchiveStatementChecks.txt` | addition | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/PreservedPhase2AllConstantChecks.txt` | addition | 208152 | `3673e9712dce28fc6ad586678507055e3feb2da682913ae6cd7a0472a5504da7` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/PreservedPhase2StatementChecks.txt` | addition | 181685 | `d333e17ee4b86a785ec5a2a2a4e4673a8096b9df2cc3f735b0b079179670d029` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/ArchiveStatementChecks.lean` | addition | 39603 | `79ce3d27b3855ab980babd71c5373cc62fe16327ca8f4c10e6f08f741035f2d5` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/ArchiveStatementChecks.txt` | addition | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/Phase2AllConstantChecks.lean` | addition | 30533 | `359b609335b73315d8ebde8a7e78baa150c6c7f931f3462f16089fb14723ed4c` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/Phase2AllConstantChecks.txt` | addition | 208152 | `3673e9712dce28fc6ad586678507055e3feb2da682913ae6cd7a0472a5504da7` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/Phase2StatementChecks.lean` | addition | 25292 | `f795f515a62ab38aacf493c105b7428572d8bfb16383f04823174d036fc186cb` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/Phase2StatementChecks.txt` | addition | 181685 | `d333e17ee4b86a785ec5a2a2a4e4673a8096b9df2cc3f735b0b079179670d029` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/aggregate_build.txt` | addition | 40 | `4681a08273185295e24199796e9ac24ff6b51ad79e6303cff0ccd142e5477488` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/archived_build.txt` | addition | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/archived_kernel_audit.txt` | addition | 134964 | `efd742fc8d5eb637230020b10c97e7aaf91aa778d683381bd99aeb418eba68d5` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/archived_milestone_preservation.txt` | addition | 80 | `247e6b0f93a9055ce9a21ee772f7ec2b783013ef105bfc2b9fb029be1ce3d610` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/archived_statement_checks.txt` | addition | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/combined_kernel_audit.txt` | addition | 191333 | `b10c561352ad35436b80a21f251c073c5eef2538344e369d4cd253ade9f390ef` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_AffectedPartition.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_AlternatingGraph.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_Basic.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_BoundingBox.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_BoundingBoxCounterexamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_BoundingBoxExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_BoundingBoxReconstruction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_ComponentCardinality.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_Examples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_ExchangedArcGeometry.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_ExchangedCells.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_FiniteCardinality.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_FiniteCycles.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_GeometricExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_GeometricSkeleton.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_GeometricSupport.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_JoinSplitExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_JoinSplitIdentity.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_Lattice.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_LocalSurgery.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_Matching.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_OrbitCorrespondence.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_Phase2_All.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_Phase2_CurrentPermutation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_Phase2_EntryPorts.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBox.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBoxExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_Phase2_IntervalGeometry.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_Phase2_IntervalSupportReconstruction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitch.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitchExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstruction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstructionExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_Phase2_SegmentPermutation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_Phase2_SwitchCompatibility.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_Phase2_SwitchFactorisation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_ReconstructionBijection.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_ReconstructionConnectivity.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_ReconstructionExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_SegmentExtraction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_SegmentGeometry.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_SequentialRepairing.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_SurgeryComputation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_TilingConnectivity.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_TruchetOrientation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_TruchetTiles.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_UnaffectedComponents.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/lake_version.txt` | addition | 53 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/lean_version.txt` | addition | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/verification_summary.json` | addition | 32201 | `09f7526d0a4edc0a170402fcdf324b18b98ea08993fb3244ccbbb6a9cf1f17fc` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/archive_readonly_verification.txt` | addition | 2259 | `f92918f6f5fbb7454ce27a22ffdeb4c648738c4e7da0b17c06ca53ad5dad1409` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/authorised_update_results.json` | addition | 440 | `4e995bfa5aa480b613396fe106181c97f7b1e79e275da0711ded7fd9fba2370a` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/combined_kernel_audit.txt` | addition | 293768 | `c3b271bde57266e925de25cc58ca18b4c6425cc0a9a1ed82dea84f4eb3f755e3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/compile_All.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/compile_CompanionHypergraph.txt` | addition | 698 | `90f773cc39e3500d66e8c9bfa73f7c4d7975fd65d54c6ff53f584bef5565b9cf` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/compile_CompanionIncidence.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/compile_GammaPhysicalExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/compile_GammaPieces.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/compile_GammaStar.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/compile_GammaStarExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/compile_InteractionBlocks.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/compile_InteractionBlocksExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/compile_LocalIncidence.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/compile_LocalIncidenceExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/compile_RoutingHypergraph.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/compile_RoutingHypergraphExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/lake_build.txt` | addition | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/lake_version.txt` | addition | 53 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/lean_version.txt` | addition | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/output_hashes.json` | addition | 12357 | `cb376f0af65c40155f37799466228274bf3c2d6dcac09715351852b14b71990b` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/phase3_build.txt` | addition | 798 | `d6be4570733b27825041d238a3a7ca410f90819ea405eff67198b833bb79e5e9` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/phase3_declarations.json` | addition | 126152 | `315a49032bc21d36969daca34d268a3ac62775a34f1d49ddbb87009f3cb76801` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/phase3_kernel_audit.txt` | addition | 102435 | `d285b011f02b984ec917dc68d357ddb267e4271a223de477986e584ac4b89da5` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/physical_example_results.json` | addition | 112213 | `cdca1b8a9cad6818a4f44262600903b878b56e6cee7825ddad0f91ba7553bc7c` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/probes/Phase3AllConstantChecks.lean` | addition | 56776 | `5f0d1c14e08a6f1c96a09cfb9db6d4b760ae6c63793a7e4bbc1e4b13edbe59c1` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/probes/Phase3StatementChecks.lean` | addition | 43039 | `548b9c082d7609b30c80d7567d5483afb815d55f524f066cf8ed69fb064f8c03` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/probes/PreservedArchiveStatementChecks.lean` | addition | 39560 | `c155dab2b11aeb6e7c851bec5956a23c40f05d8588e42e27763e634decb5f770` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/probes/PreservedPhase2AllConstantChecks.lean` | addition | 30490 | `35b9313a1601da691c543699462927dfae8ceb78707053762ccb11a0d2fceecc` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/probes/PreservedPhase2StatementChecks.lean` | addition | 25249 | `041fdd1e0c68c9c6d5158d1b59ed9a4d2f488d65945988fa424d131e8e84b195` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/verification_summary.json` | addition | 11699 | `397c3834de9fcb2e5d35e38d8978fa93e25cbf87e021d994b968ccc687ac3291` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/gates/G5/whitespace_checks.json` | addition | 782 | `80a31dcb807897a1940c42653d6866d1700afa60805f4ebb4a22c12732ecadd0` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/preflight_results.json` | addition | 881 | `04f09f4345930704b5bcb5929a7e463da4a504aea3152ac42823411851c0bb11` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/preservation_manifest.json` | addition | 336499 | `d4dda349ff6d459060e812bf0643d57c3781327ed8083d37e82a7f0ce30ced9c` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_evidence/theorem_crosswalk.json` | addition | 299690 | `8cc664b81822400d2bfb8fb048a4867ccc1e2ccd469718cd05031300442fd414` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4b_report.md` | addition | 43532 | `cd9c1662ef9a1511a6d8df2c0c0d8e04c53fe405dce05dfb8ec6c01c782b506d` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/completion_results.json` | addition | 175870 | `f95dca194c8151b9081d028dbe9e080a7709c693860dbe949e8e8da5b456d163` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/All.lean.authorised.diff` | addition | 624 | `761013418e9624b33a87e08f41ff695e773b7e5e37291bb8124eeca26c5d6649` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/D5b4c_b_all_constant_statements.txt` | addition | 142995 | `afe632c73da8ad52dc8366572504e82977d2f18be3d67773459f5ec0ce79cf19` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/D5b4c_b_declaration_statements.txt` | addition | 113944 | `e7b3c9b58edd4f120daa9fb9fe11e97ce7d524b311062786ac3d59c372db5272` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/D5b4c_b_declarations.json` | addition | 40084 | `366901eee04ad5c1a385d7f49c91c61699fa29163cde9a2597febd1b1173e309` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/D5b4c_b_generated_constants.json` | addition | 4705 | `d6baea67c82e4e4d35faccb4bdd211bf31617a522615eac7d4f44d048719fdd5` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/D5b4c_b_kernel_audit.txt` | addition | 34169 | `f7e86703dc6363aac31481840afe70b7750e9bee3dce1ac77dd81707606e85fe` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/D5b4c_b_theorem_statements.txt` | addition | 95657 | `98bac43507dda149464da38430853ac7119782ae3dd032a76c520fd287f9e67b` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/Phase3AllConstantChecks.txt` | addition | 563969 | `78b4d6dcd4ebdf4a9ccbcb0e9ab2a2908137731cc73488457c1248ef60c10bcf` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/Phase3StatementChecks.txt` | addition | 441461 | `846c0245013a4cb3e365a6f98fec1f295abaa6a57e7600c7fa440922a2642d8d` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/PreservedArchiveStatementChecks.txt` | addition | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/PreservedPhase2AllConstantChecks.txt` | addition | 208152 | `3673e9712dce28fc6ad586678507055e3feb2da682913ae6cd7a0472a5504da7` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/PreservedPhase2StatementChecks.txt` | addition | 181685 | `d333e17ee4b86a785ec5a2a2a4e4673a8096b9df2cc3f735b0b079179670d029` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/ArchiveStatementChecks.lean` | addition | 39603 | `79ce3d27b3855ab980babd71c5373cc62fe16327ca8f4c10e6f08f741035f2d5` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/ArchiveStatementChecks.txt` | addition | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/Phase2AllConstantChecks.lean` | addition | 30533 | `359b609335b73315d8ebde8a7e78baa150c6c7f931f3462f16089fb14723ed4c` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/Phase2AllConstantChecks.txt` | addition | 208152 | `3673e9712dce28fc6ad586678507055e3feb2da682913ae6cd7a0472a5504da7` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/Phase2StatementChecks.lean` | addition | 25292 | `f795f515a62ab38aacf493c105b7428572d8bfb16383f04823174d036fc186cb` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/Phase2StatementChecks.txt` | addition | 181685 | `d333e17ee4b86a785ec5a2a2a4e4673a8096b9df2cc3f735b0b079179670d029` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/aggregate_build.txt` | addition | 40 | `4681a08273185295e24199796e9ac24ff6b51ad79e6303cff0ccd142e5477488` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/archived_build.txt` | addition | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/archived_kernel_audit.txt` | addition | 134964 | `efd742fc8d5eb637230020b10c97e7aaf91aa778d683381bd99aeb418eba68d5` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/archived_milestone_preservation.txt` | addition | 80 | `247e6b0f93a9055ce9a21ee772f7ec2b783013ef105bfc2b9fb029be1ce3d610` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/archived_statement_checks.txt` | addition | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/combined_kernel_audit.txt` | addition | 191333 | `b10c561352ad35436b80a21f251c073c5eef2538344e369d4cd253ade9f390ef` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_AffectedPartition.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_AlternatingGraph.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_Basic.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_BoundingBox.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_BoundingBoxCounterexamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_BoundingBoxExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_BoundingBoxReconstruction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_ComponentCardinality.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_Examples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_ExchangedArcGeometry.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_ExchangedCells.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_FiniteCardinality.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_FiniteCycles.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_GeometricExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_GeometricSkeleton.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_GeometricSupport.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_JoinSplitExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_JoinSplitIdentity.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_Lattice.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_LocalSurgery.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_Matching.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_OrbitCorrespondence.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_All.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_CurrentPermutation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_EntryPorts.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBox.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBoxExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_IntervalGeometry.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_IntervalSupportReconstruction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitch.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitchExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstruction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstructionExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_SegmentPermutation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_SwitchCompatibility.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_SwitchFactorisation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_ReconstructionBijection.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_ReconstructionConnectivity.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_ReconstructionExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_SegmentExtraction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_SegmentGeometry.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_SequentialRepairing.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_SurgeryComputation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_TilingConnectivity.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_TruchetOrientation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_TruchetTiles.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_UnaffectedComponents.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/lake_version.txt` | addition | 53 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/lean_version.txt` | addition | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly/verification_summary.json` | addition | 32199 | `2712ca9bf7d930e09532c1c3909dda131410d04f949d1a18b36f5398cfda8f25` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/archive_readonly_verification.txt` | addition | 2259 | `f92918f6f5fbb7454ce27a22ffdeb4c648738c4e7da0b17c06ca53ad5dad1409` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/authorised_update_results.json` | addition | 440 | `161affb2f9d615ea7ae4a2902a41040473c79a392078988f42b676fff89cb675` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/combined_kernel_audit.txt` | addition | 327937 | `42a9a58defd38fc68ae8c272f6019b982e10e16c016918a1766c6143f251f482` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/compile_All.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/compile_CompanionHypergraph.txt` | addition | 698 | `90f773cc39e3500d66e8c9bfa73f7c4d7975fd65d54c6ff53f584bef5565b9cf` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/compile_CompanionIncidence.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/compile_GammaPhysicalExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/compile_GammaPieces.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/compile_GammaReturn.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/compile_GammaReturnExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/compile_GammaReturnFactorisation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/compile_GammaReturnFactorisationExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/compile_GammaReturnOrbitExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/compile_GammaReturnOrbits.txt` | addition | 460 | `ed650cac294fbef4772910762c70c411fc015fd8dde994a0147af600f04a2f76` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/compile_GammaSlotExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/compile_GammaSlots.txt` | addition | 862 | `e17f3296b317cde1972b99ab354305199b06a02b70c1ccd83a24d5f6c48d8b46` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/compile_GammaStar.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/compile_GammaStarExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/compile_InteractionBlocks.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/compile_InteractionBlocksExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/compile_LocalIncidence.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/compile_LocalIncidenceExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/compile_RoutingHypergraph.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/compile_RoutingHypergraphExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/lake_build.txt` | addition | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/lake_version.txt` | addition | 53 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/lean_version.txt` | addition | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/output_hashes.json` | addition | 16415 | `44d8ace94a13446f4eac2acb28fab41d2ee7e0192881c22d1bb296369ce46674` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/phase3_build.txt` | addition | 2229 | `3e0041f1b44a543bddc40c3c02114e9dd1c0447e7c0433403513b85d043323a9` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/phase3_declarations.json` | addition | 166233 | `94dc660fd609f56941bdfa2e69ff0ca0d90adf7cb4e7cbbeeecb767b2e962303` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/phase3_kernel_audit.txt` | addition | 136604 | `cb785aa03b0e58d36246760868f97fd481b2ead2371e0ea8172e1cd74382eeb1` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/physical_example_results.json` | addition | 91223 | `5f06599ca0eeffedac6ece191e6d23560bba823c63927b8ac79ed5d8acbdfcdd` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/probes/Phase3AllConstantChecks.lean` | addition | 76020 | `d1fd0f053e42efd688600e014eed2fbe43ce9d17fdec1563245ca8507e9a158b` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/probes/Phase3StatementChecks.lean` | addition | 57359 | `43fbd5c11187a5ae4df110436635518d2c3401d5218e4d3acac429cbfcb963e3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/probes/PreservedArchiveStatementChecks.lean` | addition | 39560 | `c155dab2b11aeb6e7c851bec5956a23c40f05d8588e42e27763e634decb5f770` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/probes/PreservedPhase2AllConstantChecks.lean` | addition | 30490 | `35b9313a1601da691c543699462927dfae8ceb78707053762ccb11a0d2fceecc` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/probes/PreservedPhase2StatementChecks.lean` | addition | 25249 | `041fdd1e0c68c9c6d5158d1b59ed9a4d2f488d65945988fa424d131e8e84b195` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/source_snapshot/TurmiteLean/Phase3/All.lean` | addition | 909 | `30ef886d5956803ba9f97aed3614477bd145aaa8f8f9e70770b2352b291ac298` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/source_snapshot/TurmiteLean/Phase3/CompanionHypergraph.lean` | addition | 55593 | `f42ef812bcdcec9879cfb192fb681a6e630de83447b6b0afc80c093dbbcad60d` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/source_snapshot/TurmiteLean/Phase3/CompanionIncidence.lean` | addition | 14828 | `4cf0dad3a8c892532db928f13da9bd0d4744b6e60c688d9b69ea9f6748643e7c` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaPhysicalExamples.lean` | addition | 34336 | `4ee1f6b165be2c38d2ea0e42f6c525601734ee2e5bf62aaa8f6baa998d4f6844` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaPieces.lean` | addition | 23972 | `8c45ffbcf577ed54aaaf4d6b6d44af53e02b309a74252efe62ed64cca6999f45` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaReturn.lean` | addition | 13096 | `f3df349da9879c28f5daf2fdd77319633137f1bb3800e56383f736779cf28943` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaReturnExamples.lean` | addition | 15701 | `1e7f02e00fea9c05a265e765046b1d3a7a82b7f80fa277b5534cabbfd121b7e0` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaReturnFactorisation.lean` | addition | 4513 | `0d7181ec3f9f14c1186abecbe5b391300f2ff53bffb82a52c836c074e74f8974` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean` | addition | 15251 | `fa7d7ed9ea4e4db984a98b97c0d852e463ea94319fc4788a43e07b174fdfa59a` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaReturnOrbitExamples.lean` | addition | 8016 | `bd8c3eae70cb59c567ba31646404db68f9ec383c56bfb3f7b39c6a0a4e1e12af` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaReturnOrbits.lean` | addition | 13606 | `4cafb21a0575fccd04b67e521e8a0bde35c10df3aad62a11d1d60a786c91885a` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaSlotExamples.lean` | addition | 7360 | `eb964589fc0002558770db1783f946e784f7f2d0bb8c07e32cfe70c78e722146` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaSlots.lean` | addition | 22006 | `cc8bb63f033f53cd3f5b70788e4f4cb58f3e4ce0dde68954b29a5531be1191ef` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaStar.lean` | addition | 9092 | `ac3e92c7b92583b0d016f3c6f48198047df4ecd9fb862ff2b6f156f2c3fdb17a` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaStarExamples.lean` | addition | 31721 | `9f38cd7158f0ef1651cb92c4c53395cc3963dedd24cc9f971c438d1acbf846b9` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/source_snapshot/TurmiteLean/Phase3/InteractionBlocks.lean` | addition | 26187 | `18c3941d2f899c71b47721b7f92eca46354ff2f59528ee255fde489b20cf9a9b` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/source_snapshot/TurmiteLean/Phase3/InteractionBlocksExamples.lean` | addition | 27683 | `4411178c5fa15b9499728f041c7c7a50a3be41a67790b4a7ba5f8d05913eac12` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/source_snapshot/TurmiteLean/Phase3/LocalIncidence.lean` | addition | 12950 | `4e00fe3e262cd0db1d9118c680970a6a2952ae4d94881fbd30ebd1cf860e7037` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/source_snapshot/TurmiteLean/Phase3/LocalIncidenceExamples.lean` | addition | 11128 | `775b691b7f75d4e43fb4c8f4980d68124389605356c38f8f03be93a18bcb437b` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/source_snapshot/TurmiteLean/Phase3/RoutingHypergraph.lean` | addition | 14232 | `92d26e04efe7b2e53a59a51b23cfa895385946dbfd0771ee90633e4b2bf1c305` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/source_snapshot/TurmiteLean/Phase3/RoutingHypergraphExamples.lean` | addition | 10351 | `b7e88f4fc0e3c4b6d37c6c9b7a922e8a7e77f45357b28aa2f79fa6c1050232ee` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/source_snapshot/scripts/phase3/verify_D5b4c.py` | addition | 15950 | `17f0fb741e51a8b774d1ebe316c0bafefc6f2f07b27053ff06ecd3f444ea56f9` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/source_snapshot/scripts/verify_phase3.sh` | addition | 223 | `378c9b720ccc44e8aa948239dbf4658160e326b5cb31e523df6866473a62dba3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/verification_summary.json` | addition | 15705 | `41908cf1bbeaebc20a81c321571b61659e3fc03cdf8a14529d459252041ccd78` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/verify_phase3.sh.authorised.diff` | addition | 469 | `8629984951a57ae4e6609496af0a82af5df0ed6b22758697b653e03e87f670f0` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/final/whitespace_checks.json` | addition | 1193 | `dc6820dca329caa4fcfc9975f6bbb82cdaf0aeace6a0081430e1a68effc8e731` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1/verification_summary.json` | addition | 250 | `4b125bcc5fa12bd3fe90189bfc17f0ec2d5ec5a83abdcc93d921d5b230afb464` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/All.lean.authorised.diff` | addition | 328 | `4f52bb3a0e634ece46888ad9c5b33839d658bda892ac06cd482ce1f764a69484` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/D5b4c_b_all_constant_statements.txt` | addition | 42682 | `060727be51ff6c61b20027d4fa1507b80a8fa8b8d05a61fcc314cd094f7b2f9d` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/D5b4c_b_declaration_statements.txt` | addition | 37406 | `f8cca8af95cd9d4339a42c0c847447ccdb2c775caee3bf97229f0bd517fcb6c0` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/D5b4c_b_declarations.json` | addition | 11210 | `2b48a658253b628bb4722454ea9a926cf371c7dcecec041c626ab358a20f7f0b` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/D5b4c_b_generated_constants.json` | addition | 647 | `98da4a6da108048fff0bd33b9d2ebbd0aafcd8c4c631d97bd8573f86f0c52676` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/D5b4c_b_kernel_audit.txt` | addition | 8832 | `9a5b825ba1303f5fb5f45eeeb86ffaf23844f6ebeaad0fbdab1dba170076ad74` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/D5b4c_b_theorem_statements.txt` | addition | 32771 | `af8853b668d8e5aba4a52940e495b14861da0cc1d358a3153fa7cdfebdbe4757` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/Phase3AllConstantChecks.txt` | addition | 463656 | `fb531cb655e745a659d612693c9920a342c0fe4ae356cf360bd0f2dbcef4575b` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/Phase3StatementChecks.txt` | addition | 364923 | `ceef3d8a25c774056220db527e36d5a22fa133146e85ce3eda1ec828aa0a86bd` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/PreservedArchiveStatementChecks.txt` | addition | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/PreservedPhase2AllConstantChecks.txt` | addition | 208152 | `3673e9712dce28fc6ad586678507055e3feb2da682913ae6cd7a0472a5504da7` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/PreservedPhase2StatementChecks.txt` | addition | 181685 | `d333e17ee4b86a785ec5a2a2a4e4673a8096b9df2cc3f735b0b079179670d029` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/ArchiveStatementChecks.lean` | addition | 39603 | `79ce3d27b3855ab980babd71c5373cc62fe16327ca8f4c10e6f08f741035f2d5` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/ArchiveStatementChecks.txt` | addition | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/Phase2AllConstantChecks.lean` | addition | 30533 | `359b609335b73315d8ebde8a7e78baa150c6c7f931f3462f16089fb14723ed4c` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/Phase2AllConstantChecks.txt` | addition | 208152 | `3673e9712dce28fc6ad586678507055e3feb2da682913ae6cd7a0472a5504da7` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/Phase2StatementChecks.lean` | addition | 25292 | `f795f515a62ab38aacf493c105b7428572d8bfb16383f04823174d036fc186cb` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/Phase2StatementChecks.txt` | addition | 181685 | `d333e17ee4b86a785ec5a2a2a4e4673a8096b9df2cc3f735b0b079179670d029` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/aggregate_build.txt` | addition | 40 | `4681a08273185295e24199796e9ac24ff6b51ad79e6303cff0ccd142e5477488` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/archived_build.txt` | addition | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/archived_kernel_audit.txt` | addition | 134964 | `efd742fc8d5eb637230020b10c97e7aaf91aa778d683381bd99aeb418eba68d5` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/archived_milestone_preservation.txt` | addition | 80 | `247e6b0f93a9055ce9a21ee772f7ec2b783013ef105bfc2b9fb029be1ce3d610` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/archived_statement_checks.txt` | addition | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/combined_kernel_audit.txt` | addition | 191333 | `b10c561352ad35436b80a21f251c073c5eef2538344e369d4cd253ade9f390ef` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_AffectedPartition.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_AlternatingGraph.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_Basic.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_BoundingBox.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_BoundingBoxCounterexamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_BoundingBoxExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_BoundingBoxReconstruction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_ComponentCardinality.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_Examples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_ExchangedArcGeometry.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_ExchangedCells.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_FiniteCardinality.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_FiniteCycles.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_GeometricExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_GeometricSkeleton.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_GeometricSupport.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_JoinSplitExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_JoinSplitIdentity.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_Lattice.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_LocalSurgery.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_Matching.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_OrbitCorrespondence.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_Phase2_All.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_Phase2_CurrentPermutation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_Phase2_EntryPorts.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBox.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBoxExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_Phase2_IntervalGeometry.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_Phase2_IntervalSupportReconstruction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitch.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitchExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstruction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstructionExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_Phase2_SegmentPermutation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_Phase2_SwitchCompatibility.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_Phase2_SwitchFactorisation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_ReconstructionBijection.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_ReconstructionConnectivity.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_ReconstructionExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_SegmentExtraction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_SegmentGeometry.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_SequentialRepairing.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_SurgeryComputation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_TilingConnectivity.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_TruchetOrientation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_TruchetTiles.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_UnaffectedComponents.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/lake_version.txt` | addition | 53 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/lean_version.txt` | addition | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/verification_summary.json` | addition | 32190 | `57722c8bac3f21e66ce146af576c52fb6228a6706072890547879a49731776c5` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly_verification.txt` | addition | 2259 | `f92918f6f5fbb7454ce27a22ffdeb4c648738c4e7da0b17c06ca53ad5dad1409` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/authorised_update_results.json` | addition | 440 | `00828a207b99be5e05bbab673d402a6e8f409b845f79d350b519e9f49870710f` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/combined_kernel_audit.txt` | addition | 302600 | `18b0070fb203b56e6c060b28448e56af8ca91acf0c397711b3201a887d60c978` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/compile_All.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/compile_CompanionHypergraph.txt` | addition | 698 | `90f773cc39e3500d66e8c9bfa73f7c4d7975fd65d54c6ff53f584bef5565b9cf` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/compile_CompanionIncidence.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/compile_GammaPhysicalExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/compile_GammaPieces.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/compile_GammaSlotExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/compile_GammaSlots.txt` | addition | 862 | `e17f3296b317cde1972b99ab354305199b06a02b70c1ccd83a24d5f6c48d8b46` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/compile_GammaStar.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/compile_GammaStarExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/compile_InteractionBlocks.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/compile_InteractionBlocksExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/compile_LocalIncidence.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/compile_LocalIncidenceExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/compile_RoutingHypergraph.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/compile_RoutingHypergraphExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/lake_build.txt` | addition | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/lake_version.txt` | addition | 53 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/lean_version.txt` | addition | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/output_hashes.json` | addition | 14961 | `426de2ee9d34132f8eab9b4ec267a4621b759fed0aa2ae5370fc55bdca1e47de` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/phase3_build.txt` | addition | 1711 | `6d22400b6ef5dcc42945aca566e911f52eafd2089dbd70e0a1b5b6c467e752e8` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/phase3_declarations.json` | addition | 137359 | `96340c96d1a96ffb964dd68d37c409549e3a0949980ddb7ddf5d61a0e29391df` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/phase3_kernel_audit.txt` | addition | 111267 | `debfe47c8e8c2a83a8b8fe5ccd1cfba736022d20aebbbd7b84997c4acd5b1adb` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/physical_example_results.json` | addition | 23291 | `8c08b86e3263b744e47ce0e314a61e9e203cd96fa2970760f27c87226ad99d6c` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/probes/Phase3AllConstantChecks.lean` | addition | 61404 | `e18fc30cc634b374a59981132e227f5f95566201f1bfa739de34d64479151aa2` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/probes/Phase3StatementChecks.lean` | addition | 46990 | `4578b97f2874fa95f73e52f036999d7073afb6c9c5d2e2989b1d3076ee6559ca` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/probes/PreservedArchiveStatementChecks.lean` | addition | 39560 | `c155dab2b11aeb6e7c851bec5956a23c40f05d8588e42e27763e634decb5f770` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/probes/PreservedPhase2AllConstantChecks.lean` | addition | 30490 | `35b9313a1601da691c543699462927dfae8ceb78707053762ccb11a0d2fceecc` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/probes/PreservedPhase2StatementChecks.lean` | addition | 25249 | `041fdd1e0c68c9c6d5158d1b59ed9a4d2f488d65945988fa424d131e8e84b195` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/source_snapshot/TurmiteLean/Phase3/All.lean` | addition | 620 | `ad6baf6250e6919977614c5b90b75b84a544705b162357d8edd6c47f9f1e5f7d` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/source_snapshot/TurmiteLean/Phase3/CompanionHypergraph.lean` | addition | 55593 | `f42ef812bcdcec9879cfb192fb681a6e630de83447b6b0afc80c093dbbcad60d` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/source_snapshot/TurmiteLean/Phase3/CompanionIncidence.lean` | addition | 14828 | `4cf0dad3a8c892532db928f13da9bd0d4744b6e60c688d9b69ea9f6748643e7c` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/source_snapshot/TurmiteLean/Phase3/GammaPhysicalExamples.lean` | addition | 34336 | `4ee1f6b165be2c38d2ea0e42f6c525601734ee2e5bf62aaa8f6baa998d4f6844` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/source_snapshot/TurmiteLean/Phase3/GammaPieces.lean` | addition | 23972 | `8c45ffbcf577ed54aaaf4d6b6d44af53e02b309a74252efe62ed64cca6999f45` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/source_snapshot/TurmiteLean/Phase3/GammaSlotExamples.lean` | addition | 7360 | `eb964589fc0002558770db1783f946e784f7f2d0bb8c07e32cfe70c78e722146` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/source_snapshot/TurmiteLean/Phase3/GammaSlots.lean` | addition | 22006 | `cc8bb63f033f53cd3f5b70788e4f4cb58f3e4ce0dde68954b29a5531be1191ef` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/source_snapshot/TurmiteLean/Phase3/GammaStar.lean` | addition | 9092 | `ac3e92c7b92583b0d016f3c6f48198047df4ecd9fb862ff2b6f156f2c3fdb17a` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/source_snapshot/TurmiteLean/Phase3/GammaStarExamples.lean` | addition | 31721 | `9f38cd7158f0ef1651cb92c4c53395cc3963dedd24cc9f971c438d1acbf846b9` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/source_snapshot/TurmiteLean/Phase3/InteractionBlocks.lean` | addition | 26187 | `18c3941d2f899c71b47721b7f92eca46354ff2f59528ee255fde489b20cf9a9b` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/source_snapshot/TurmiteLean/Phase3/InteractionBlocksExamples.lean` | addition | 27683 | `4411178c5fa15b9499728f041c7c7a50a3be41a67790b4a7ba5f8d05913eac12` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/source_snapshot/TurmiteLean/Phase3/LocalIncidence.lean` | addition | 12950 | `4e00fe3e262cd0db1d9118c680970a6a2952ae4d94881fbd30ebd1cf860e7037` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/source_snapshot/TurmiteLean/Phase3/LocalIncidenceExamples.lean` | addition | 11128 | `775b691b7f75d4e43fb4c8f4980d68124389605356c38f8f03be93a18bcb437b` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/source_snapshot/TurmiteLean/Phase3/RoutingHypergraph.lean` | addition | 14232 | `92d26e04efe7b2e53a59a51b23cfa895385946dbfd0771ee90633e4b2bf1c305` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/source_snapshot/TurmiteLean/Phase3/RoutingHypergraphExamples.lean` | addition | 10351 | `b7e88f4fc0e3c4b6d37c6c9b7a922e8a7e77f45357b28aa2f79fa6c1050232ee` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/source_snapshot/scripts/phase3/verify_D5b4c.py` | addition | 14885 | `13c736189ac264ad96d16ab1ee2f4a9d77f81dc6f6b537fb4fc5607715368063` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/source_snapshot/scripts/verify_phase3.sh` | addition | 223 | `378c9b720ccc44e8aa948239dbf4658160e326b5cb31e523df6866473a62dba3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/verification_summary.json` | addition | 12678 | `336b6074af1d2e07c3ca236a057fcea9a9685a4903eba5021996b74ed8fbd70f` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/verify_phase3.sh.authorised.diff` | addition | 469 | `1b6787b0ae2d2991bd95155091b5dbc872e67f080da2ba08ab85d14d3361c249` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R1_pass/whitespace_checks.json` | addition | 874 | `2bcd9652e8bac7932ec452f5c278a78d78521b92047edbee5fd8cc9d14a06cb0` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/All.lean.authorised.diff` | addition | 414 | `28f6feaee8500365393bbc262867574d062179366a9c82bd5ce1db9b8b64e1bb` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/D5b4c_b_all_constant_statements.txt` | addition | 82338 | `bd7094c806feb34f52948b4681c09c2f2308fd3671bf00a7ab6fe0b03dc0ac16` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/D5b4c_b_declaration_statements.txt` | addition | 67010 | `ac87b87b0f03f385baf59e86c4594511c738a8ea1c79cc1c24aefaac13cccc6b` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/D5b4c_b_declarations.json` | addition | 21974 | `d5adb2aa0282247b46cd3a195943884e279fbd59fe0a1a27bdd06d0f15a6935e` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/D5b4c_b_generated_constants.json` | addition | 2484 | `15b314c782a4ffa0e353acb6f37e1e0aff76b04b0f0d736557b09dfb08dd04f0` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/D5b4c_b_kernel_audit.txt` | addition | 18889 | `81f3e37ef228954f6d0117ec6605ed9ed176b35cd7d25cefff3cc732bd5ff258` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/D5b4c_b_theorem_statements.txt` | addition | 57909 | `c626af20596ebbde4b89d26018b19a0ba16f481a512b66714b07ef05b306b769` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/Phase3AllConstantChecks.txt` | addition | 503312 | `fe912dc549fbc3d087a104e4cc8104cada476793f3a2e6da0ae3791af8d0f0de` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/Phase3StatementChecks.txt` | addition | 394527 | `326a55088c73e36663e7ec0f449c3c166938d9d1fa3670ec14c9ef6efb6b253b` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/PreservedArchiveStatementChecks.txt` | addition | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/PreservedPhase2AllConstantChecks.txt` | addition | 208152 | `3673e9712dce28fc6ad586678507055e3feb2da682913ae6cd7a0472a5504da7` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/PreservedPhase2StatementChecks.txt` | addition | 181685 | `d333e17ee4b86a785ec5a2a2a4e4673a8096b9df2cc3f735b0b079179670d029` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/ArchiveStatementChecks.lean` | addition | 39603 | `79ce3d27b3855ab980babd71c5373cc62fe16327ca8f4c10e6f08f741035f2d5` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/ArchiveStatementChecks.txt` | addition | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/Phase2AllConstantChecks.lean` | addition | 30533 | `359b609335b73315d8ebde8a7e78baa150c6c7f931f3462f16089fb14723ed4c` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/Phase2AllConstantChecks.txt` | addition | 208152 | `3673e9712dce28fc6ad586678507055e3feb2da682913ae6cd7a0472a5504da7` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/Phase2StatementChecks.lean` | addition | 25292 | `f795f515a62ab38aacf493c105b7428572d8bfb16383f04823174d036fc186cb` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/Phase2StatementChecks.txt` | addition | 181685 | `d333e17ee4b86a785ec5a2a2a4e4673a8096b9df2cc3f735b0b079179670d029` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/aggregate_build.txt` | addition | 40 | `4681a08273185295e24199796e9ac24ff6b51ad79e6303cff0ccd142e5477488` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/archived_build.txt` | addition | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/archived_kernel_audit.txt` | addition | 134964 | `efd742fc8d5eb637230020b10c97e7aaf91aa778d683381bd99aeb418eba68d5` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/archived_milestone_preservation.txt` | addition | 80 | `247e6b0f93a9055ce9a21ee772f7ec2b783013ef105bfc2b9fb029be1ce3d610` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/archived_statement_checks.txt` | addition | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/combined_kernel_audit.txt` | addition | 191333 | `b10c561352ad35436b80a21f251c073c5eef2538344e369d4cd253ade9f390ef` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_AffectedPartition.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_AlternatingGraph.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_Basic.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_BoundingBox.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_BoundingBoxCounterexamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_BoundingBoxExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_BoundingBoxReconstruction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_ComponentCardinality.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_Examples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_ExchangedArcGeometry.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_ExchangedCells.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_FiniteCardinality.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_FiniteCycles.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_GeometricExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_GeometricSkeleton.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_GeometricSupport.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_JoinSplitExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_JoinSplitIdentity.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_Lattice.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_LocalSurgery.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_Matching.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_OrbitCorrespondence.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_Phase2_All.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_Phase2_CurrentPermutation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_Phase2_EntryPorts.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBox.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBoxExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_Phase2_IntervalGeometry.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_Phase2_IntervalSupportReconstruction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitch.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitchExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstruction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstructionExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_Phase2_SegmentPermutation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_Phase2_SwitchCompatibility.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_Phase2_SwitchFactorisation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_ReconstructionBijection.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_ReconstructionConnectivity.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_ReconstructionExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_SegmentExtraction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_SegmentGeometry.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_SequentialRepairing.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_SurgeryComputation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_TilingConnectivity.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_TruchetOrientation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_TruchetTiles.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_UnaffectedComponents.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/lake_version.txt` | addition | 53 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/lean_version.txt` | addition | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/verification_summary.json` | addition | 32198 | `8bd13bf7f10e46e3e493de30f631611e65e457be05ebd147e95b5756fbcce931` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly_verification.txt` | addition | 2259 | `f92918f6f5fbb7454ce27a22ffdeb4c648738c4e7da0b17c06ca53ad5dad1409` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/authorised_update_results.json` | addition | 440 | `0651045357f07a9ec46f54b48b509b0ac65a421043eee57c1acd266608469059` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/combined_kernel_audit.txt` | addition | 312657 | `f06e5de0606dabd43d4cb797e21471f2cc474d2062de2ee351a0a3ee093a4351` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/compile_All.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/compile_CompanionHypergraph.txt` | addition | 698 | `90f773cc39e3500d66e8c9bfa73f7c4d7975fd65d54c6ff53f584bef5565b9cf` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/compile_CompanionIncidence.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/compile_GammaPhysicalExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/compile_GammaPieces.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/compile_GammaReturn.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/compile_GammaReturnExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/compile_GammaSlotExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/compile_GammaSlots.txt` | addition | 862 | `e17f3296b317cde1972b99ab354305199b06a02b70c1ccd83a24d5f6c48d8b46` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/compile_GammaStar.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/compile_GammaStarExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/compile_InteractionBlocks.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/compile_InteractionBlocksExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/compile_LocalIncidence.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/compile_LocalIncidenceExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/compile_RoutingHypergraph.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/compile_RoutingHypergraphExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/lake_build.txt` | addition | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/lake_version.txt` | addition | 53 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/lean_version.txt` | addition | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/output_hashes.json` | addition | 15421 | `bedb561a61cd092bed6de4ef97be21042352cbcb991412b1b14495f5c6c349d4` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/phase3_build.txt` | addition | 1759 | `ed74ed3aca11dc0afd161191f281ffc651b8a49e55bf8f9937c1d859e3b47122` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/phase3_declarations.json` | addition | 148123 | `167608df67b713695e3f718bd47bcd2304da186f430b2675a46a9f169862810c` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/phase3_kernel_audit.txt` | addition | 121324 | `6a3e3c48f6ea4082e4074390128ad37cce9ce7f1397ed4959c1f5653add99cd3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/physical_example_results.json` | addition | 53318 | `1c6469dce559f58078f2cde43a83d3ffc8fd06af86f6b1a5242927e95d459316` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/probes/Phase3AllConstantChecks.lean` | addition | 67201 | `3b9613bc195da3ac0251d34cc0770d359383b5d91ae4f93f443b7bf152d1ee93` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/probes/Phase3StatementChecks.lean` | addition | 50863 | `b995041aee339718a5a5ec39a98533ce1aa2124e3ed8d62183f5f35052358a79` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/probes/PreservedArchiveStatementChecks.lean` | addition | 39560 | `c155dab2b11aeb6e7c851bec5956a23c40f05d8588e42e27763e634decb5f770` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/probes/PreservedPhase2AllConstantChecks.lean` | addition | 30490 | `35b9313a1601da691c543699462927dfae8ceb78707053762ccb11a0d2fceecc` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/probes/PreservedPhase2StatementChecks.lean` | addition | 25249 | `041fdd1e0c68c9c6d5158d1b59ed9a4d2f488d65945988fa424d131e8e84b195` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/source_snapshot/TurmiteLean/Phase3/All.lean` | addition | 704 | `1308f0e801ab84b6a29cb827b1abd291a406408fa3f3da59a4568b6a95f2c048` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/source_snapshot/TurmiteLean/Phase3/CompanionHypergraph.lean` | addition | 55593 | `f42ef812bcdcec9879cfb192fb681a6e630de83447b6b0afc80c093dbbcad60d` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/source_snapshot/TurmiteLean/Phase3/CompanionIncidence.lean` | addition | 14828 | `4cf0dad3a8c892532db928f13da9bd0d4744b6e60c688d9b69ea9f6748643e7c` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/source_snapshot/TurmiteLean/Phase3/GammaPhysicalExamples.lean` | addition | 34336 | `4ee1f6b165be2c38d2ea0e42f6c525601734ee2e5bf62aaa8f6baa998d4f6844` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/source_snapshot/TurmiteLean/Phase3/GammaPieces.lean` | addition | 23972 | `8c45ffbcf577ed54aaaf4d6b6d44af53e02b309a74252efe62ed64cca6999f45` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/source_snapshot/TurmiteLean/Phase3/GammaReturn.lean` | addition | 13096 | `f3df349da9879c28f5daf2fdd77319633137f1bb3800e56383f736779cf28943` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/source_snapshot/TurmiteLean/Phase3/GammaReturnExamples.lean` | addition | 15701 | `1e7f02e00fea9c05a265e765046b1d3a7a82b7f80fa277b5534cabbfd121b7e0` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/source_snapshot/TurmiteLean/Phase3/GammaSlotExamples.lean` | addition | 7360 | `eb964589fc0002558770db1783f946e784f7f2d0bb8c07e32cfe70c78e722146` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/source_snapshot/TurmiteLean/Phase3/GammaSlots.lean` | addition | 22006 | `cc8bb63f033f53cd3f5b70788e4f4cb58f3e4ce0dde68954b29a5531be1191ef` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/source_snapshot/TurmiteLean/Phase3/GammaStar.lean` | addition | 9092 | `ac3e92c7b92583b0d016f3c6f48198047df4ecd9fb862ff2b6f156f2c3fdb17a` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/source_snapshot/TurmiteLean/Phase3/GammaStarExamples.lean` | addition | 31721 | `9f38cd7158f0ef1651cb92c4c53395cc3963dedd24cc9f971c438d1acbf846b9` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/source_snapshot/TurmiteLean/Phase3/InteractionBlocks.lean` | addition | 26187 | `18c3941d2f899c71b47721b7f92eca46354ff2f59528ee255fde489b20cf9a9b` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/source_snapshot/TurmiteLean/Phase3/InteractionBlocksExamples.lean` | addition | 27683 | `4411178c5fa15b9499728f041c7c7a50a3be41a67790b4a7ba5f8d05913eac12` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/source_snapshot/TurmiteLean/Phase3/LocalIncidence.lean` | addition | 12950 | `4e00fe3e262cd0db1d9118c680970a6a2952ae4d94881fbd30ebd1cf860e7037` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/source_snapshot/TurmiteLean/Phase3/LocalIncidenceExamples.lean` | addition | 11128 | `775b691b7f75d4e43fb4c8f4980d68124389605356c38f8f03be93a18bcb437b` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/source_snapshot/TurmiteLean/Phase3/RoutingHypergraph.lean` | addition | 14232 | `92d26e04efe7b2e53a59a51b23cfa895385946dbfd0771ee90633e4b2bf1c305` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/source_snapshot/TurmiteLean/Phase3/RoutingHypergraphExamples.lean` | addition | 10351 | `b7e88f4fc0e3c4b6d37c6c9b7a922e8a7e77f45357b28aa2f79fa6c1050232ee` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/source_snapshot/scripts/phase3/verify_D5b4c.py` | addition | 15326 | `f70fd5992f7dc553af81b612968da26232a9e7bedf6f5bcc5b71af108a3b3b83` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/source_snapshot/scripts/verify_phase3.sh` | addition | 223 | `378c9b720ccc44e8aa948239dbf4658160e326b5cb31e523df6866473a62dba3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/verification_summary.json` | addition | 13666 | `495d9e1288ea40117392d183a199de1850f15dcf681a197c4935a567e9878c69` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/verify_phase3.sh.authorised.diff` | addition | 469 | `dbab26ad6aac1d3ac8108a44463d7900d1f94b1b7b8364d7e2991a4e3a5f7b72` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R2/whitespace_checks.json` | addition | 968 | `48df0ff392bfdf19cc446b8dd5094858cdc9a35aea5ad168e1b19db2c5c271a6` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/All.lean.authorised.diff` | addition | 526 | `1b3ed2dd8ca0f5e6044c1fd79646d1b2ea92e3cc7d6324502d2ccad4639d3c20` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/D5b4c_b_all_constant_statements.txt` | addition | 105559 | `3238fafe3de88b2f2db79f2b2c4c2281daccae5f2a83fdc435bd3aa68a3e9ef2` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/D5b4c_b_declaration_statements.txt` | addition | 87272 | `3415fd2c41e2c32fe6e3933e9cbbdcb395f22109d848761f671c6741b2e86fd4` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/D5b4c_b_declarations.json` | addition | 30113 | `0bb8479c06aba0b04e97c466bb56f173ff95941a38af80f6882dc630fcef0674` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/D5b4c_b_generated_constants.json` | addition | 3510 | `32214b2e5feefefc5c72371ee3b30f06231b5ce23def780fa0dfed192e167975` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/D5b4c_b_kernel_audit.txt` | addition | 25324 | `3b920b52a7af65b17993ddc3d2753b24068affb98723c986a768de95c4c296ea` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/D5b4c_b_theorem_statements.txt` | addition | 74598 | `ab215af899da7e209b8897b6bcea2d8f2c6be6c77e5271162e47ec429c24828c` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/Phase3AllConstantChecks.txt` | addition | 526533 | `cdf88a9f44588768014674d1178d4ff62d44f81cc98f0a1893d73a789e4c5010` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/Phase3StatementChecks.txt` | addition | 414789 | `ee39fe37dab12bc8f9458be0f57feb93df1653ad1846ae6ee7267b8f474ec301` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/PreservedArchiveStatementChecks.txt` | addition | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/PreservedPhase2AllConstantChecks.txt` | addition | 208152 | `3673e9712dce28fc6ad586678507055e3feb2da682913ae6cd7a0472a5504da7` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/PreservedPhase2StatementChecks.txt` | addition | 181685 | `d333e17ee4b86a785ec5a2a2a4e4673a8096b9df2cc3f735b0b079179670d029` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/ArchiveStatementChecks.lean` | addition | 39603 | `79ce3d27b3855ab980babd71c5373cc62fe16327ca8f4c10e6f08f741035f2d5` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/ArchiveStatementChecks.txt` | addition | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/Phase2AllConstantChecks.lean` | addition | 30533 | `359b609335b73315d8ebde8a7e78baa150c6c7f931f3462f16089fb14723ed4c` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/Phase2AllConstantChecks.txt` | addition | 208152 | `3673e9712dce28fc6ad586678507055e3feb2da682913ae6cd7a0472a5504da7` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/Phase2StatementChecks.lean` | addition | 25292 | `f795f515a62ab38aacf493c105b7428572d8bfb16383f04823174d036fc186cb` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/Phase2StatementChecks.txt` | addition | 181685 | `d333e17ee4b86a785ec5a2a2a4e4673a8096b9df2cc3f735b0b079179670d029` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/aggregate_build.txt` | addition | 40 | `4681a08273185295e24199796e9ac24ff6b51ad79e6303cff0ccd142e5477488` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/archived_build.txt` | addition | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/archived_kernel_audit.txt` | addition | 134964 | `efd742fc8d5eb637230020b10c97e7aaf91aa778d683381bd99aeb418eba68d5` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/archived_milestone_preservation.txt` | addition | 80 | `247e6b0f93a9055ce9a21ee772f7ec2b783013ef105bfc2b9fb029be1ce3d610` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/archived_statement_checks.txt` | addition | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/combined_kernel_audit.txt` | addition | 191333 | `b10c561352ad35436b80a21f251c073c5eef2538344e369d4cd253ade9f390ef` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_AffectedPartition.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_AlternatingGraph.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_Basic.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_BoundingBox.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_BoundingBoxCounterexamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_BoundingBoxExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_BoundingBoxReconstruction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_ComponentCardinality.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_Examples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_ExchangedArcGeometry.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_ExchangedCells.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_FiniteCardinality.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_FiniteCycles.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_GeometricExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_GeometricSkeleton.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_GeometricSupport.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_JoinSplitExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_JoinSplitIdentity.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_Lattice.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_LocalSurgery.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_Matching.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_OrbitCorrespondence.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_Phase2_All.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_Phase2_CurrentPermutation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_Phase2_EntryPorts.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBox.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBoxExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_Phase2_IntervalGeometry.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_Phase2_IntervalSupportReconstruction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitch.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitchExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstruction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstructionExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_Phase2_SegmentPermutation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_Phase2_SwitchCompatibility.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_Phase2_SwitchFactorisation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_ReconstructionBijection.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_ReconstructionConnectivity.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_ReconstructionExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_SegmentExtraction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_SegmentGeometry.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_SequentialRepairing.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_SurgeryComputation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_TilingConnectivity.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_TruchetOrientation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_TruchetTiles.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_UnaffectedComponents.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/lake_version.txt` | addition | 53 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/lean_version.txt` | addition | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/verification_summary.json` | addition | 32197 | `2648d8e21f5f58cb7103d6319b46c321176113b743d5c78c6589dce814d83bd2` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly_verification.txt` | addition | 2259 | `f92918f6f5fbb7454ce27a22ffdeb4c648738c4e7da0b17c06ca53ad5dad1409` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/authorised_update_results.json` | addition | 440 | `0543b66a2fe63d5c35a0d5a45b65e2a81332d2b34a850bbadc04ed0d6a052265` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/combined_kernel_audit.txt` | addition | 319092 | `a9de105c62f310520123c62fa035c61bc258d273d29e038650a7a86517c8e03f` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/compile_All.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/compile_CompanionHypergraph.txt` | addition | 698 | `90f773cc39e3500d66e8c9bfa73f7c4d7975fd65d54c6ff53f584bef5565b9cf` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/compile_CompanionIncidence.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/compile_GammaPhysicalExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/compile_GammaPieces.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/compile_GammaReturn.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/compile_GammaReturnExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/compile_GammaReturnFactorisation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/compile_GammaReturnFactorisationExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/compile_GammaSlotExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/compile_GammaSlots.txt` | addition | 862 | `e17f3296b317cde1972b99ab354305199b06a02b70c1ccd83a24d5f6c48d8b46` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/compile_GammaStar.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/compile_GammaStarExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/compile_InteractionBlocks.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/compile_InteractionBlocksExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/compile_LocalIncidence.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/compile_LocalIncidenceExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/compile_RoutingHypergraph.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/compile_RoutingHypergraphExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/lake_build.txt` | addition | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/lake_version.txt` | addition | 53 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/lean_version.txt` | addition | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/output_hashes.json` | addition | 15933 | `a3faf8c45f6c7fd245384847481c63f310914bcefa6a1b4f0f43a8322fd364ea` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/phase3_build.txt` | addition | 1759 | `bcac623a6e66413c18bb7fd10c93a4c2f1791a441d0622bf8cf91a3c49f3074a` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/phase3_declarations.json` | addition | 156262 | `2461a5c17bd67ecc525f003ed1f355260c85d64c1a4a2c66e987cfe1c47a162a` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/phase3_kernel_audit.txt` | addition | 127759 | `1fd8953c2ef0cb1a0bad0fb2dcf3dd80292fa8423e569ca3f056a70fc02da136` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/physical_example_results.json` | addition | 75632 | `cb16d178e2948834c244b354b1ea3e5d0dd22473b3436e776e86fc46df11587b` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/probes/Phase3AllConstantChecks.lean` | addition | 71326 | `78d49b21ea04d5d560b48c84f4344171e87862f9a38879aedd661464ae47f32b` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/probes/Phase3StatementChecks.lean` | addition | 53923 | `a08fe0917339022d08c3190e54796c10f4e7c45fcf4894583c11038cfca7efd5` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/probes/PreservedArchiveStatementChecks.lean` | addition | 39560 | `c155dab2b11aeb6e7c851bec5956a23c40f05d8588e42e27763e634decb5f770` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/probes/PreservedPhase2AllConstantChecks.lean` | addition | 30490 | `35b9313a1601da691c543699462927dfae8ceb78707053762ccb11a0d2fceecc` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/probes/PreservedPhase2StatementChecks.lean` | addition | 25249 | `041fdd1e0c68c9c6d5158d1b59ed9a4d2f488d65945988fa424d131e8e84b195` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/source_snapshot/TurmiteLean/Phase3/All.lean` | addition | 814 | `d6eedba3f7501f6597e3d5de579d867fda2cccaec0d60b6b94d1c653f2ca2377` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/source_snapshot/TurmiteLean/Phase3/CompanionHypergraph.lean` | addition | 55593 | `f42ef812bcdcec9879cfb192fb681a6e630de83447b6b0afc80c093dbbcad60d` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/source_snapshot/TurmiteLean/Phase3/CompanionIncidence.lean` | addition | 14828 | `4cf0dad3a8c892532db928f13da9bd0d4744b6e60c688d9b69ea9f6748643e7c` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/source_snapshot/TurmiteLean/Phase3/GammaPhysicalExamples.lean` | addition | 34336 | `4ee1f6b165be2c38d2ea0e42f6c525601734ee2e5bf62aaa8f6baa998d4f6844` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/source_snapshot/TurmiteLean/Phase3/GammaPieces.lean` | addition | 23972 | `8c45ffbcf577ed54aaaf4d6b6d44af53e02b309a74252efe62ed64cca6999f45` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/source_snapshot/TurmiteLean/Phase3/GammaReturn.lean` | addition | 13096 | `f3df349da9879c28f5daf2fdd77319633137f1bb3800e56383f736779cf28943` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/source_snapshot/TurmiteLean/Phase3/GammaReturnExamples.lean` | addition | 15701 | `1e7f02e00fea9c05a265e765046b1d3a7a82b7f80fa277b5534cabbfd121b7e0` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/source_snapshot/TurmiteLean/Phase3/GammaReturnFactorisation.lean` | addition | 4513 | `0d7181ec3f9f14c1186abecbe5b391300f2ff53bffb82a52c836c074e74f8974` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/source_snapshot/TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean` | addition | 15251 | `fa7d7ed9ea4e4db984a98b97c0d852e463ea94319fc4788a43e07b174fdfa59a` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/source_snapshot/TurmiteLean/Phase3/GammaSlotExamples.lean` | addition | 7360 | `eb964589fc0002558770db1783f946e784f7f2d0bb8c07e32cfe70c78e722146` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/source_snapshot/TurmiteLean/Phase3/GammaSlots.lean` | addition | 22006 | `cc8bb63f033f53cd3f5b70788e4f4cb58f3e4ce0dde68954b29a5531be1191ef` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/source_snapshot/TurmiteLean/Phase3/GammaStar.lean` | addition | 9092 | `ac3e92c7b92583b0d016f3c6f48198047df4ecd9fb862ff2b6f156f2c3fdb17a` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/source_snapshot/TurmiteLean/Phase3/GammaStarExamples.lean` | addition | 31721 | `9f38cd7158f0ef1651cb92c4c53395cc3963dedd24cc9f971c438d1acbf846b9` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/source_snapshot/TurmiteLean/Phase3/InteractionBlocks.lean` | addition | 26187 | `18c3941d2f899c71b47721b7f92eca46354ff2f59528ee255fde489b20cf9a9b` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/source_snapshot/TurmiteLean/Phase3/InteractionBlocksExamples.lean` | addition | 27683 | `4411178c5fa15b9499728f041c7c7a50a3be41a67790b4a7ba5f8d05913eac12` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/source_snapshot/TurmiteLean/Phase3/LocalIncidence.lean` | addition | 12950 | `4e00fe3e262cd0db1d9118c680970a6a2952ae4d94881fbd30ebd1cf860e7037` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/source_snapshot/TurmiteLean/Phase3/LocalIncidenceExamples.lean` | addition | 11128 | `775b691b7f75d4e43fb4c8f4980d68124389605356c38f8f03be93a18bcb437b` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/source_snapshot/TurmiteLean/Phase3/RoutingHypergraph.lean` | addition | 14232 | `92d26e04efe7b2e53a59a51b23cfa895385946dbfd0771ee90633e4b2bf1c305` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/source_snapshot/TurmiteLean/Phase3/RoutingHypergraphExamples.lean` | addition | 10351 | `b7e88f4fc0e3c4b6d37c6c9b7a922e8a7e77f45357b28aa2f79fa6c1050232ee` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/source_snapshot/scripts/phase3/verify_D5b4c.py` | addition | 15602 | `38852dc4ce0ad3b9fb24094a8acc1a59d2533fdd503c44b2e1137ea317cabf50` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/source_snapshot/scripts/verify_phase3.sh` | addition | 223 | `378c9b720ccc44e8aa948239dbf4658160e326b5cb31e523df6866473a62dba3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/verification_summary.json` | addition | 14716 | `a5008131fd03cf9428f8091672a6ee68179df86935ee1cf5cdecb9338ec0ea69` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/verify_phase3.sh.authorised.diff` | addition | 469 | `73e0cf511ec2d4bdb7c62901baa93412d4f3926d8b7095a6593d72ff217be3d8` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R3/whitespace_checks.json` | addition | 1088 | `102fc2e87bb4e01946e48cc7182c245882d21ff25d86e34d95908a7dadbebe62` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/All.lean.authorised.diff` | addition | 624 | `761013418e9624b33a87e08f41ff695e773b7e5e37291bb8124eeca26c5d6649` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/D5b4c_b_all_constant_statements.txt` | addition | 142995 | `afe632c73da8ad52dc8366572504e82977d2f18be3d67773459f5ec0ce79cf19` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/D5b4c_b_declaration_statements.txt` | addition | 113944 | `e7b3c9b58edd4f120daa9fb9fe11e97ce7d524b311062786ac3d59c372db5272` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/D5b4c_b_declarations.json` | addition | 40084 | `366901eee04ad5c1a385d7f49c91c61699fa29163cde9a2597febd1b1173e309` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/D5b4c_b_generated_constants.json` | addition | 4705 | `d6baea67c82e4e4d35faccb4bdd211bf31617a522615eac7d4f44d048719fdd5` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/D5b4c_b_kernel_audit.txt` | addition | 34169 | `f7e86703dc6363aac31481840afe70b7750e9bee3dce1ac77dd81707606e85fe` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/D5b4c_b_theorem_statements.txt` | addition | 95657 | `98bac43507dda149464da38430853ac7119782ae3dd032a76c520fd287f9e67b` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/Phase3AllConstantChecks.txt` | addition | 563969 | `78b4d6dcd4ebdf4a9ccbcb0e9ab2a2908137731cc73488457c1248ef60c10bcf` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/Phase3StatementChecks.txt` | addition | 441461 | `846c0245013a4cb3e365a6f98fec1f295abaa6a57e7600c7fa440922a2642d8d` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/PreservedArchiveStatementChecks.txt` | addition | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/PreservedPhase2AllConstantChecks.txt` | addition | 208152 | `3673e9712dce28fc6ad586678507055e3feb2da682913ae6cd7a0472a5504da7` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/PreservedPhase2StatementChecks.txt` | addition | 181685 | `d333e17ee4b86a785ec5a2a2a4e4673a8096b9df2cc3f735b0b079179670d029` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/ArchiveStatementChecks.lean` | addition | 39603 | `79ce3d27b3855ab980babd71c5373cc62fe16327ca8f4c10e6f08f741035f2d5` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/ArchiveStatementChecks.txt` | addition | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/Phase2AllConstantChecks.lean` | addition | 30533 | `359b609335b73315d8ebde8a7e78baa150c6c7f931f3462f16089fb14723ed4c` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/Phase2AllConstantChecks.txt` | addition | 208152 | `3673e9712dce28fc6ad586678507055e3feb2da682913ae6cd7a0472a5504da7` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/Phase2StatementChecks.lean` | addition | 25292 | `f795f515a62ab38aacf493c105b7428572d8bfb16383f04823174d036fc186cb` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/Phase2StatementChecks.txt` | addition | 181685 | `d333e17ee4b86a785ec5a2a2a4e4673a8096b9df2cc3f735b0b079179670d029` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/aggregate_build.txt` | addition | 40 | `4681a08273185295e24199796e9ac24ff6b51ad79e6303cff0ccd142e5477488` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/archived_build.txt` | addition | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/archived_kernel_audit.txt` | addition | 134964 | `efd742fc8d5eb637230020b10c97e7aaf91aa778d683381bd99aeb418eba68d5` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/archived_milestone_preservation.txt` | addition | 80 | `247e6b0f93a9055ce9a21ee772f7ec2b783013ef105bfc2b9fb029be1ce3d610` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/archived_statement_checks.txt` | addition | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/combined_kernel_audit.txt` | addition | 191333 | `b10c561352ad35436b80a21f251c073c5eef2538344e369d4cd253ade9f390ef` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_AffectedPartition.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_AlternatingGraph.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_Basic.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_BoundingBox.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_BoundingBoxCounterexamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_BoundingBoxExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_BoundingBoxReconstruction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_ComponentCardinality.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_Examples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_ExchangedArcGeometry.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_ExchangedCells.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_FiniteCardinality.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_FiniteCycles.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_GeometricExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_GeometricSkeleton.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_GeometricSupport.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_JoinSplitExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_JoinSplitIdentity.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_Lattice.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_LocalSurgery.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_Matching.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_OrbitCorrespondence.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_Phase2_All.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_Phase2_CurrentPermutation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_Phase2_EntryPorts.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBox.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBoxExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_Phase2_IntervalGeometry.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_Phase2_IntervalSupportReconstruction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitch.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitchExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstruction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstructionExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_Phase2_SegmentPermutation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_Phase2_SwitchCompatibility.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_Phase2_SwitchFactorisation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_ReconstructionBijection.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_ReconstructionConnectivity.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_ReconstructionExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_SegmentExtraction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_SegmentGeometry.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_SequentialRepairing.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_SurgeryComputation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_TilingConnectivity.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_TruchetOrientation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_TruchetTiles.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_UnaffectedComponents.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/lake_version.txt` | addition | 53 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/lean_version.txt` | addition | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/verification_summary.json` | addition | 32195 | `6f7e9756e5de316a38bb3d051bdf7f8da22d631a3b2d0efe2584d883606da3f0` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly_verification.txt` | addition | 2259 | `f92918f6f5fbb7454ce27a22ffdeb4c648738c4e7da0b17c06ca53ad5dad1409` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/authorised_update_results.json` | addition | 440 | `161affb2f9d615ea7ae4a2902a41040473c79a392078988f42b676fff89cb675` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/combined_kernel_audit.txt` | addition | 327937 | `42a9a58defd38fc68ae8c272f6019b982e10e16c016918a1766c6143f251f482` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/compile_All.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/compile_CompanionHypergraph.txt` | addition | 698 | `90f773cc39e3500d66e8c9bfa73f7c4d7975fd65d54c6ff53f584bef5565b9cf` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/compile_CompanionIncidence.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/compile_GammaPhysicalExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/compile_GammaPieces.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/compile_GammaReturn.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/compile_GammaReturnExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/compile_GammaReturnFactorisation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/compile_GammaReturnFactorisationExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/compile_GammaReturnOrbitExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/compile_GammaReturnOrbits.txt` | addition | 460 | `ed650cac294fbef4772910762c70c411fc015fd8dde994a0147af600f04a2f76` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/compile_GammaSlotExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/compile_GammaSlots.txt` | addition | 862 | `e17f3296b317cde1972b99ab354305199b06a02b70c1ccd83a24d5f6c48d8b46` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/compile_GammaStar.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/compile_GammaStarExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/compile_InteractionBlocks.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/compile_InteractionBlocksExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/compile_LocalIncidence.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/compile_LocalIncidenceExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/compile_RoutingHypergraph.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/compile_RoutingHypergraphExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/lake_build.txt` | addition | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/lake_version.txt` | addition | 53 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/lean_version.txt` | addition | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/output_hashes.json` | addition | 16415 | `9f2e697eb331031a64e129f43e665051b55d6114de3f2075ba76f5a127758d66` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/phase3_build.txt` | addition | 2277 | `59f8dbc78639d9f4e25f721c6934b80105af8e6688987e694e27d6663c51f905` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/phase3_declarations.json` | addition | 166233 | `94dc660fd609f56941bdfa2e69ff0ca0d90adf7cb4e7cbbeeecb767b2e962303` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/phase3_kernel_audit.txt` | addition | 136604 | `cb785aa03b0e58d36246760868f97fd481b2ead2371e0ea8172e1cd74382eeb1` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/physical_example_results.json` | addition | 91223 | `5f06599ca0eeffedac6ece191e6d23560bba823c63927b8ac79ed5d8acbdfcdd` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/probes/Phase3AllConstantChecks.lean` | addition | 76020 | `d1fd0f053e42efd688600e014eed2fbe43ce9d17fdec1563245ca8507e9a158b` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/probes/Phase3StatementChecks.lean` | addition | 57359 | `43fbd5c11187a5ae4df110436635518d2c3401d5218e4d3acac429cbfcb963e3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/probes/PreservedArchiveStatementChecks.lean` | addition | 39560 | `c155dab2b11aeb6e7c851bec5956a23c40f05d8588e42e27763e634decb5f770` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/probes/PreservedPhase2AllConstantChecks.lean` | addition | 30490 | `35b9313a1601da691c543699462927dfae8ceb78707053762ccb11a0d2fceecc` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/probes/PreservedPhase2StatementChecks.lean` | addition | 25249 | `041fdd1e0c68c9c6d5158d1b59ed9a4d2f488d65945988fa424d131e8e84b195` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/source_snapshot/TurmiteLean/Phase3/All.lean` | addition | 909 | `30ef886d5956803ba9f97aed3614477bd145aaa8f8f9e70770b2352b291ac298` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/source_snapshot/TurmiteLean/Phase3/CompanionHypergraph.lean` | addition | 55593 | `f42ef812bcdcec9879cfb192fb681a6e630de83447b6b0afc80c093dbbcad60d` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/source_snapshot/TurmiteLean/Phase3/CompanionIncidence.lean` | addition | 14828 | `4cf0dad3a8c892532db928f13da9bd0d4744b6e60c688d9b69ea9f6748643e7c` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/source_snapshot/TurmiteLean/Phase3/GammaPhysicalExamples.lean` | addition | 34336 | `4ee1f6b165be2c38d2ea0e42f6c525601734ee2e5bf62aaa8f6baa998d4f6844` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/source_snapshot/TurmiteLean/Phase3/GammaPieces.lean` | addition | 23972 | `8c45ffbcf577ed54aaaf4d6b6d44af53e02b309a74252efe62ed64cca6999f45` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/source_snapshot/TurmiteLean/Phase3/GammaReturn.lean` | addition | 13096 | `f3df349da9879c28f5daf2fdd77319633137f1bb3800e56383f736779cf28943` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/source_snapshot/TurmiteLean/Phase3/GammaReturnExamples.lean` | addition | 15701 | `1e7f02e00fea9c05a265e765046b1d3a7a82b7f80fa277b5534cabbfd121b7e0` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/source_snapshot/TurmiteLean/Phase3/GammaReturnFactorisation.lean` | addition | 4513 | `0d7181ec3f9f14c1186abecbe5b391300f2ff53bffb82a52c836c074e74f8974` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/source_snapshot/TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean` | addition | 15251 | `fa7d7ed9ea4e4db984a98b97c0d852e463ea94319fc4788a43e07b174fdfa59a` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/source_snapshot/TurmiteLean/Phase3/GammaReturnOrbitExamples.lean` | addition | 8016 | `bd8c3eae70cb59c567ba31646404db68f9ec383c56bfb3f7b39c6a0a4e1e12af` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/source_snapshot/TurmiteLean/Phase3/GammaReturnOrbits.lean` | addition | 13606 | `4cafb21a0575fccd04b67e521e8a0bde35c10df3aad62a11d1d60a786c91885a` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/source_snapshot/TurmiteLean/Phase3/GammaSlotExamples.lean` | addition | 7360 | `eb964589fc0002558770db1783f946e784f7f2d0bb8c07e32cfe70c78e722146` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/source_snapshot/TurmiteLean/Phase3/GammaSlots.lean` | addition | 22006 | `cc8bb63f033f53cd3f5b70788e4f4cb58f3e4ce0dde68954b29a5531be1191ef` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/source_snapshot/TurmiteLean/Phase3/GammaStar.lean` | addition | 9092 | `ac3e92c7b92583b0d016f3c6f48198047df4ecd9fb862ff2b6f156f2c3fdb17a` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/source_snapshot/TurmiteLean/Phase3/GammaStarExamples.lean` | addition | 31721 | `9f38cd7158f0ef1651cb92c4c53395cc3963dedd24cc9f971c438d1acbf846b9` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/source_snapshot/TurmiteLean/Phase3/InteractionBlocks.lean` | addition | 26187 | `18c3941d2f899c71b47721b7f92eca46354ff2f59528ee255fde489b20cf9a9b` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/source_snapshot/TurmiteLean/Phase3/InteractionBlocksExamples.lean` | addition | 27683 | `4411178c5fa15b9499728f041c7c7a50a3be41a67790b4a7ba5f8d05913eac12` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/source_snapshot/TurmiteLean/Phase3/LocalIncidence.lean` | addition | 12950 | `4e00fe3e262cd0db1d9118c680970a6a2952ae4d94881fbd30ebd1cf860e7037` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/source_snapshot/TurmiteLean/Phase3/LocalIncidenceExamples.lean` | addition | 11128 | `775b691b7f75d4e43fb4c8f4980d68124389605356c38f8f03be93a18bcb437b` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/source_snapshot/TurmiteLean/Phase3/RoutingHypergraph.lean` | addition | 14232 | `92d26e04efe7b2e53a59a51b23cfa895385946dbfd0771ee90633e4b2bf1c305` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/source_snapshot/TurmiteLean/Phase3/RoutingHypergraphExamples.lean` | addition | 10351 | `b7e88f4fc0e3c4b6d37c6c9b7a922e8a7e77f45357b28aa2f79fa6c1050232ee` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/source_snapshot/scripts/phase3/verify_D5b4c.py` | addition | 15950 | `17f0fb741e51a8b774d1ebe316c0bafefc6f2f07b27053ff06ecd3f444ea56f9` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/source_snapshot/scripts/verify_phase3.sh` | addition | 223 | `378c9b720ccc44e8aa948239dbf4658160e326b5cb31e523df6866473a62dba3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/verification_summary.json` | addition | 15727 | `950efa939bc2ffb8e9e18f725e0a422212a072466b909c59e3fea88caa61b54d` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/verify_phase3.sh.authorised.diff` | addition | 469 | `8629984951a57ae4e6609496af0a82af5df0ed6b22758697b653e03e87f670f0` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/gates/R4/whitespace_checks.json` | addition | 1193 | `dc6820dca329caa4fcfc9975f6bbb82cdaf0aeace6a0081430e1a68effc8e731` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/preflight_results.json` | addition | 256 | `d6c40856e3dd224ca169fa6d07c936e07e4f469e1d2acb50dfffe0b37b43f3f9` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_evidence/preservation_manifest.json` | addition | 553550 | `a76c24ac9d0c41a2652a2f36023bb42122e61a9bd584dc0d92c75e4ee70a54c3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_b_report.md` | addition | 22320 | `263120faaf57aa10529fc5b3bde5b822af593f25c8671b9cbbb3101720ea5773` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_gamma_return_specification.md` | addition | 40019 | `128fa033f37f0095b1749cc37b69722d6369b3d75def1fd94aa75056fbcde4b9` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b4c_implementation_plan.md` | addition | 19948 | `15c34ee7d2532703b3dcdec37d2008085df312b2050ce7b9e9ad498a852c7725` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5a_geometric_specification.md` | addition | 37460 | `eb0152c7ec7ccc48d16ddeef0973ae09b2e4b595315bef5fb6e083fe9c5ff2c2` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5a_implementation_plan.md` | addition | 26953 | `cb275bf873896e62e3b31356497e5f1323f46a9f2afe0229c91cc48638bd3b2a` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/completion/output_hashes.json` | addition | 395 | `1b2ace9e2a047148bba093da6f22db02597c83f713ba89cf608b6f226203efb4` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/completion/per_gate_integrity.json` | addition | 1256 | `69435fde2d4a52b1a20c68b0299f815fdeff48a9f43e4c2993e912131b694021` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/completion/project_file_hashes.json` | addition | 516068 | `ae536faefd406a346a2b69f9b76579cc25938b9b3cf7d7818d5c1fe80affccae` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/completion/scope_and_git_state.json` | addition | 293452 | `0bb2af67879918528937744c5167042cb12ed16237bc36a38da8b964fd1e13e4` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/completion/verification_summary.json` | addition | 2195 | `590e438ee25e5d09769c3aee444dbaf8095a1f49e29c334dd44a08a335e60be7` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/All.lean.authorised.diff` | addition | 650 | `6827ab81f9dd45255abaf8f19b2aa673994652a0856b72910968bf22bc0f5ec1` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/D5b5b_all_constant_statements.txt` | addition | 106664 | `7b2330bb5b819ed8261ac7b4a63847f383030d8ce03e130fe701df3a0066f1e2` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/D5b5b_declaration_statements.txt` | addition | 88404 | `992ed954fac916552cde65f4b1bc43a4e08a645ca0568f16d493744643da6ff4` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/D5b5b_declarations.json` | addition | 32554 | `337145e2ed3d64577cf9e430714447509643264ba2f0c7456d69d6d0c380360c` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/D5b5b_generated_constants.json` | addition | 4228 | `2cf72d69d11646ed97bd148572a19b6c975538751689f56dba35aa31a736ae9d` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/D5b5b_kernel_audit.txt` | addition | 26671 | `cf1b266e0ca957a770a2f4fb047b73c26d94c10d7664a36e0b2710d3f540eae7` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt` | addition | 76567 | `ba8ce48b9bb6a098848cd8d85f9313408d58b17ca6b7e9a62b5bcbc523e98c81` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/Phase3AllConstantChecks.txt` | addition | 670633 | `924d5984f59edada7d09a6ebcc21d92bbe8d5d00da65031c2a80da65fabd7a1b` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/Phase3StatementChecks.txt` | addition | 529865 | `5dbd680deaa609c3aa23fb6b63a8c59543cdb39a244a2ef73482d73bb9acc2f6` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/PreservedArchiveStatementChecks.txt` | addition | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/PreservedPhase2AllConstantChecks.txt` | addition | 208152 | `3673e9712dce28fc6ad586678507055e3feb2da682913ae6cd7a0472a5504da7` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/PreservedPhase2StatementChecks.txt` | addition | 181685 | `d333e17ee4b86a785ec5a2a2a4e4673a8096b9df2cc3f735b0b079179670d029` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/ArchiveStatementChecks.lean` | addition | 39603 | `79ce3d27b3855ab980babd71c5373cc62fe16327ca8f4c10e6f08f741035f2d5` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/ArchiveStatementChecks.txt` | addition | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/Phase2AllConstantChecks.lean` | addition | 30533 | `359b609335b73315d8ebde8a7e78baa150c6c7f931f3462f16089fb14723ed4c` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/Phase2AllConstantChecks.txt` | addition | 208152 | `3673e9712dce28fc6ad586678507055e3feb2da682913ae6cd7a0472a5504da7` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/Phase2StatementChecks.lean` | addition | 25292 | `f795f515a62ab38aacf493c105b7428572d8bfb16383f04823174d036fc186cb` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/Phase2StatementChecks.txt` | addition | 181685 | `d333e17ee4b86a785ec5a2a2a4e4673a8096b9df2cc3f735b0b079179670d029` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/aggregate_build.txt` | addition | 40 | `4681a08273185295e24199796e9ac24ff6b51ad79e6303cff0ccd142e5477488` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/archived_build.txt` | addition | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/archived_kernel_audit.txt` | addition | 134964 | `efd742fc8d5eb637230020b10c97e7aaf91aa778d683381bd99aeb418eba68d5` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/archived_milestone_preservation.txt` | addition | 80 | `247e6b0f93a9055ce9a21ee772f7ec2b783013ef105bfc2b9fb029be1ce3d610` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/archived_statement_checks.txt` | addition | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/combined_kernel_audit.txt` | addition | 191333 | `b10c561352ad35436b80a21f251c073c5eef2538344e369d4cd253ade9f390ef` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_AffectedPartition.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_AlternatingGraph.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_Basic.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_BoundingBox.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_BoundingBoxCounterexamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_BoundingBoxExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_BoundingBoxReconstruction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_ComponentCardinality.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_Examples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_ExchangedArcGeometry.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_ExchangedCells.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_FiniteCardinality.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_FiniteCycles.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_GeometricExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_GeometricSkeleton.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_GeometricSupport.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_JoinSplitExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_JoinSplitIdentity.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_Lattice.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_LocalSurgery.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_Matching.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_OrbitCorrespondence.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_All.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_CurrentPermutation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_EntryPorts.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBox.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBoxExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_IntervalGeometry.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_IntervalSupportReconstruction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitch.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitchExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstruction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstructionExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_SegmentPermutation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_SwitchCompatibility.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_SwitchFactorisation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_ReconstructionBijection.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_ReconstructionConnectivity.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_ReconstructionExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_SegmentExtraction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_SegmentGeometry.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_SequentialRepairing.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_SurgeryComputation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_TilingConnectivity.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_TruchetOrientation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_TruchetTiles.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_UnaffectedComponents.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/lake_version.txt` | addition | 53 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/lean_version.txt` | addition | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly/verification_summary.json` | addition | 32195 | `7be117cec73bd6abb15e99b0d15ae038674f902fd82154da12b66d5289e955c7` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/archive_readonly_verification.txt` | addition | 2259 | `f92918f6f5fbb7454ce27a22ffdeb4c648738c4e7da0b17c06ca53ad5dad1409` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/authorised_update_results.json` | addition | 440 | `590c5b7f3403c07c5dd4418d85aff2bbba3b184bd7ebd255a6fc2e78b64582d4` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/combined_kernel_audit.txt` | addition | 354608 | `919622eed3b1097854739cc236fc2d11ce97efa1e9fe1054e6c9842183906cb2` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/compile_All.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/compile_CompanionHypergraph.txt` | addition | 698 | `90f773cc39e3500d66e8c9bfa73f7c4d7975fd65d54c6ff53f584bef5565b9cf` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/compile_CompanionIncidence.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/compile_GammaFlankingBounds.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/compile_GammaFlankingExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/compile_GammaGrowthBinExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/compile_GammaGrowthBins.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/compile_GammaPhysicalExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/compile_GammaPieces.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/compile_GammaReturn.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/compile_GammaReturnBoundingBox.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/compile_GammaReturnBoxExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/compile_GammaReturnExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/compile_GammaReturnFactorisation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/compile_GammaReturnFactorisationExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/compile_GammaReturnOrbitExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/compile_GammaReturnOrbits.txt` | addition | 460 | `ed650cac294fbef4772910762c70c411fc015fd8dde994a0147af600f04a2f76` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/compile_GammaReturnSupport.txt` | addition | 117 | `175511cbf3b5ddc10a40f9328e0f82747168fea4968d9e14b13d21b04cc90abb` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/compile_GammaReturnSupportExamples.txt` | addition | 492 | `d7cd68bd8d47744489ff42c5d53b6422ab9b86e04dec1d992b17b18987a921db` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/compile_GammaSlotExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/compile_GammaSlots.txt` | addition | 862 | `e17f3296b317cde1972b99ab354305199b06a02b70c1ccd83a24d5f6c48d8b46` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/compile_GammaStar.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/compile_GammaStarExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/compile_InteractionBlocks.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/compile_InteractionBlocksExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/compile_LocalIncidence.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/compile_LocalIncidenceExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/compile_RoutingHypergraph.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/compile_RoutingHypergraphExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/lake_build.txt` | addition | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/lake_version.txt` | addition | 53 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/lean_version.txt` | addition | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/output_hashes.json` | addition | 18332 | `277f3818907c9b80a959d9efdc6875486de9a17ccb24cfb6d27cd6b9b4ae1e0f` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/phase3_build.txt` | addition | 2964 | `eb6b2983f0720eaf501b9122d26e51c39e01b1662314e0dee08d13dc735ceaab` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/phase3_declarations.json` | addition | 198784 | `d1355aa004c11886d866ab99ff67ea0a3632a0db360428d0b6fee8e403fbb4ad` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/phase3_kernel_audit.txt` | addition | 163275 | `0633f482dc5620c37b4c1e6a0ff71f2aff46ef3c4eac2f4eb6230444d9f21dd6` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/physical_example_results.json` | addition | 92530 | `344101de01a04e5e8514d1ea87f57104952bc40b0aa6b88691cd8c2c8612a5b9` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/probes/Phase3AllConstantChecks.lean` | addition | 91419 | `5e6c1adf2a5587c19402014f740b238dcc2fb73073b4a171fa937b72d93f1bc3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/probes/Phase3StatementChecks.lean` | addition | 68323 | `fcfb9d4bc8808c6f4c1d10b1c19f51bb300ec3bbdf4bc3b32bf92f277c8addc0` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/probes/PreservedArchiveStatementChecks.lean` | addition | 39560 | `c155dab2b11aeb6e7c851bec5956a23c40f05d8588e42e27763e634decb5f770` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/probes/PreservedPhase2AllConstantChecks.lean` | addition | 30490 | `35b9313a1601da691c543699462927dfae8ceb78707053762ccb11a0d2fceecc` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/probes/PreservedPhase2StatementChecks.lean` | addition | 25249 | `041fdd1e0c68c9c6d5158d1b59ed9a4d2f488d65945988fa424d131e8e84b195` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/source_snapshot/TurmiteLean/Phase3/All.lean` | addition | 1290 | `dd9c11dcefadbba721e75f52fa6f46601f60579b7906f39ffd432b8c2c5b084b` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/source_snapshot/TurmiteLean/Phase3/CompanionHypergraph.lean` | addition | 55593 | `f42ef812bcdcec9879cfb192fb681a6e630de83447b6b0afc80c093dbbcad60d` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/source_snapshot/TurmiteLean/Phase3/CompanionIncidence.lean` | addition | 14828 | `4cf0dad3a8c892532db928f13da9bd0d4744b6e60c688d9b69ea9f6748643e7c` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaFlankingBounds.lean` | addition | 4291 | `fe6755dcd435bf010ba7481918fef05fadbf7d144f2fda05f4e3cca5b40277a9` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaFlankingExamples.lean` | addition | 5802 | `52dabf89ce3d5e311918de087913de292a0d448c9a27a753805fa7335a5b3990` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaGrowthBinExamples.lean` | addition | 13000 | `4be58b607f7aa2d8d1c51ae02f148dfff3e4f4d667747fba12a14540ea0c1d51` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaGrowthBins.lean` | addition | 9842 | `6540001b5e0aebca96e2ef67f551fe8789e35563729eff7939c479ccd1f702e4` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaPhysicalExamples.lean` | addition | 34336 | `4ee1f6b165be2c38d2ea0e42f6c525601734ee2e5bf62aaa8f6baa998d4f6844` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaPieces.lean` | addition | 23972 | `8c45ffbcf577ed54aaaf4d6b6d44af53e02b309a74252efe62ed64cca6999f45` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaReturn.lean` | addition | 13096 | `f3df349da9879c28f5daf2fdd77319633137f1bb3800e56383f736779cf28943` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaReturnBoundingBox.lean` | addition | 9970 | `a6068e4105768e93c89db4dad0b10b89af011251579279852e9b4b2632abc158` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaReturnBoxExamples.lean` | addition | 6591 | `3de2a010c1651474a8e86bd99fd047365d0eeded102af660f390f990548e18a2` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaReturnExamples.lean` | addition | 15701 | `1e7f02e00fea9c05a265e765046b1d3a7a82b7f80fa277b5534cabbfd121b7e0` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaReturnFactorisation.lean` | addition | 4513 | `0d7181ec3f9f14c1186abecbe5b391300f2ff53bffb82a52c836c074e74f8974` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean` | addition | 15251 | `fa7d7ed9ea4e4db984a98b97c0d852e463ea94319fc4788a43e07b174fdfa59a` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaReturnOrbitExamples.lean` | addition | 8016 | `bd8c3eae70cb59c567ba31646404db68f9ec383c56bfb3f7b39c6a0a4e1e12af` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaReturnOrbits.lean` | addition | 13606 | `4cafb21a0575fccd04b67e521e8a0bde35c10df3aad62a11d1d60a786c91885a` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaReturnSupport.lean` | addition | 17307 | `74407554fe88e1afa650c13043ca3bcd18c4a2fab0afbe8cd00b95a5a0d4ad75` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaReturnSupportExamples.lean` | addition | 6703 | `084d799ce771f7b831fdd338bdcbd5220d45eabbe7c101af84bddf79b4a26013` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaSlotExamples.lean` | addition | 7360 | `eb964589fc0002558770db1783f946e784f7f2d0bb8c07e32cfe70c78e722146` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaSlots.lean` | addition | 22006 | `cc8bb63f033f53cd3f5b70788e4f4cb58f3e4ce0dde68954b29a5531be1191ef` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaStar.lean` | addition | 9092 | `ac3e92c7b92583b0d016f3c6f48198047df4ecd9fb862ff2b6f156f2c3fdb17a` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaStarExamples.lean` | addition | 31721 | `9f38cd7158f0ef1651cb92c4c53395cc3963dedd24cc9f971c438d1acbf846b9` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/source_snapshot/TurmiteLean/Phase3/InteractionBlocks.lean` | addition | 26187 | `18c3941d2f899c71b47721b7f92eca46354ff2f59528ee255fde489b20cf9a9b` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/source_snapshot/TurmiteLean/Phase3/InteractionBlocksExamples.lean` | addition | 27683 | `4411178c5fa15b9499728f041c7c7a50a3be41a67790b4a7ba5f8d05913eac12` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/source_snapshot/TurmiteLean/Phase3/LocalIncidence.lean` | addition | 12950 | `4e00fe3e262cd0db1d9118c680970a6a2952ae4d94881fbd30ebd1cf860e7037` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/source_snapshot/TurmiteLean/Phase3/LocalIncidenceExamples.lean` | addition | 11128 | `775b691b7f75d4e43fb4c8f4980d68124389605356c38f8f03be93a18bcb437b` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/source_snapshot/TurmiteLean/Phase3/RoutingHypergraph.lean` | addition | 14232 | `92d26e04efe7b2e53a59a51b23cfa895385946dbfd0771ee90633e4b2bf1c305` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/source_snapshot/TurmiteLean/Phase3/RoutingHypergraphExamples.lean` | addition | 10351 | `b7e88f4fc0e3c4b6d37c6c9b7a922e8a7e77f45357b28aa2f79fa6c1050232ee` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/source_snapshot/scripts/phase3/verify_D5b5.py` | addition | 15739 | `ef9d37545ccd7f7f8f4cc7069fbaf81ed2be3f11b7adfb326fc153127456efd4` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/source_snapshot/scripts/verify_phase3.sh` | addition | 220 | `2ebbdb7260693aa9c1d4777c13d1b0c262d7517dc228ca99fc3ddbaa9e3c4a56` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/verification_summary.json` | addition | 19731 | `dfbc9a20749257ab56b6fbe90d5ff9bdd030793c376173f169fc42e92d53f8fb` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/verify_phase3.sh.authorised.diff` | addition | 469 | `b55714e60df0d0b8f8cb4540f9b252af80632bc00dc633c0215948ccb2072dd2` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/final/whitespace_checks.json` | addition | 1613 | `4b479fec2cca30f6e827d2e48b679ffb5a964d8ada7f438a4fd06f9153f7b356` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/All.lean.authorised.diff` | addition | 360 | `7bcba7d88631acc543f969a04eff3794e8b25fb4068dd48e55183bd1efa4e6f0` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/D5b5b_all_constant_statements.txt` | addition | 36602 | `12a7fbf480846ca300d4eb4835f5674e5a1feda0290078215dd5a4d7d0880ce2` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/D5b5b_declaration_statements.txt` | addition | 29065 | `a9ad928d2bc25369be835a69d37f244f7eb3e54a0cb63f70e2f53c8641fe6916` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/D5b5b_declarations.json` | addition | 10658 | `0ec4354912d1619ac7097a97902d43dbf4a5a8bd3a0fc707b9aadd18227b6f4b` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/D5b5b_generated_constants.json` | addition | 1034 | `7bac10772168cbc3179ff186c8bcce6c2e841ef9b073ac28eb129fd291bff497` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/D5b5b_kernel_audit.txt` | addition | 8785 | `efb8a355f029cdae003b8bf753641974e674926a0b206eb908727cc40ef034f1` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/D5b5b_theorem_statements.txt` | addition | 22011 | `24ac3acec52decbdaea5ae3a297cd2cb23ac05f97cfd3a39fd2a78284c6a0cee` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/Phase3AllConstantChecks.txt` | addition | 600571 | `a6328d5333acf2b5dd0d3252398615ae27e87b9c7670cb14eae0ec87dd242d74` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/Phase3StatementChecks.txt` | addition | 470526 | `3a56ae57ac9919947526c3fac26ca1e59c168f3103cd6e9c16c47cb1f3ef9f40` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/PreservedArchiveStatementChecks.txt` | addition | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/PreservedPhase2AllConstantChecks.txt` | addition | 208152 | `3673e9712dce28fc6ad586678507055e3feb2da682913ae6cd7a0472a5504da7` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/PreservedPhase2StatementChecks.txt` | addition | 181685 | `d333e17ee4b86a785ec5a2a2a4e4673a8096b9df2cc3f735b0b079179670d029` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/ArchiveStatementChecks.lean` | addition | 39603 | `79ce3d27b3855ab980babd71c5373cc62fe16327ca8f4c10e6f08f741035f2d5` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/ArchiveStatementChecks.txt` | addition | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/Phase2AllConstantChecks.lean` | addition | 30533 | `359b609335b73315d8ebde8a7e78baa150c6c7f931f3462f16089fb14723ed4c` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/Phase2AllConstantChecks.txt` | addition | 208152 | `3673e9712dce28fc6ad586678507055e3feb2da682913ae6cd7a0472a5504da7` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/Phase2StatementChecks.lean` | addition | 25292 | `f795f515a62ab38aacf493c105b7428572d8bfb16383f04823174d036fc186cb` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/Phase2StatementChecks.txt` | addition | 181685 | `d333e17ee4b86a785ec5a2a2a4e4673a8096b9df2cc3f735b0b079179670d029` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/aggregate_build.txt` | addition | 40 | `4681a08273185295e24199796e9ac24ff6b51ad79e6303cff0ccd142e5477488` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/archived_build.txt` | addition | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/archived_kernel_audit.txt` | addition | 134964 | `efd742fc8d5eb637230020b10c97e7aaf91aa778d683381bd99aeb418eba68d5` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/archived_milestone_preservation.txt` | addition | 80 | `247e6b0f93a9055ce9a21ee772f7ec2b783013ef105bfc2b9fb029be1ce3d610` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/archived_statement_checks.txt` | addition | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/combined_kernel_audit.txt` | addition | 191333 | `b10c561352ad35436b80a21f251c073c5eef2538344e369d4cd253ade9f390ef` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_AffectedPartition.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_AlternatingGraph.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_Basic.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_BoundingBox.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_BoundingBoxCounterexamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_BoundingBoxExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_BoundingBoxReconstruction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_ComponentCardinality.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_Examples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_ExchangedArcGeometry.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_ExchangedCells.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_FiniteCardinality.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_FiniteCycles.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_GeometricExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_GeometricSkeleton.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_GeometricSupport.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_JoinSplitExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_JoinSplitIdentity.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_Lattice.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_LocalSurgery.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_Matching.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_OrbitCorrespondence.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_Phase2_All.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_Phase2_CurrentPermutation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_Phase2_EntryPorts.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBox.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBoxExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_Phase2_IntervalGeometry.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_Phase2_IntervalSupportReconstruction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitch.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitchExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstruction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstructionExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_Phase2_SegmentPermutation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_Phase2_SwitchCompatibility.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_Phase2_SwitchFactorisation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_ReconstructionBijection.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_ReconstructionConnectivity.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_ReconstructionExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_SegmentExtraction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_SegmentGeometry.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_SequentialRepairing.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_SurgeryComputation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_TilingConnectivity.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_TruchetOrientation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_TruchetTiles.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_UnaffectedComponents.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/lake_version.txt` | addition | 53 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/lean_version.txt` | addition | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/verification_summary.json` | addition | 32194 | `a03f6f93adf80ab211d72e1e315e3b53fd3bfa50bf6c15930164d6292747376e` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/archive_readonly_verification.txt` | addition | 2259 | `f92918f6f5fbb7454ce27a22ffdeb4c648738c4e7da0b17c06ca53ad5dad1409` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/authorised_update_results.json` | addition | 440 | `37b4b525637ddaf705f47b9d03a33c7726998816c4a30782e37652650dadf2b8` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/combined_kernel_audit.txt` | addition | 336722 | `50358725ec98a37dae31ace1016a92c8ecde0f5cb708be009fd946029b9adf7f` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/compile_All.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/compile_CompanionHypergraph.txt` | addition | 698 | `90f773cc39e3500d66e8c9bfa73f7c4d7975fd65d54c6ff53f584bef5565b9cf` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/compile_CompanionIncidence.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/compile_GammaPhysicalExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/compile_GammaPieces.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/compile_GammaReturn.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/compile_GammaReturnExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/compile_GammaReturnFactorisation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/compile_GammaReturnFactorisationExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/compile_GammaReturnOrbitExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/compile_GammaReturnOrbits.txt` | addition | 460 | `ed650cac294fbef4772910762c70c411fc015fd8dde994a0147af600f04a2f76` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/compile_GammaReturnSupport.txt` | addition | 117 | `175511cbf3b5ddc10a40f9328e0f82747168fea4968d9e14b13d21b04cc90abb` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/compile_GammaReturnSupportExamples.txt` | addition | 492 | `d7cd68bd8d47744489ff42c5d53b6422ab9b86e04dec1d992b17b18987a921db` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/compile_GammaSlotExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/compile_GammaSlots.txt` | addition | 862 | `e17f3296b317cde1972b99ab354305199b06a02b70c1ccd83a24d5f6c48d8b46` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/compile_GammaStar.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/compile_GammaStarExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/compile_InteractionBlocks.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/compile_InteractionBlocksExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/compile_LocalIncidence.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/compile_LocalIncidenceExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/compile_RoutingHypergraph.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/compile_RoutingHypergraphExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/lake_build.txt` | addition | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/lake_version.txt` | addition | 53 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/lean_version.txt` | addition | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/output_hashes.json` | addition | 16890 | `d54d717637da49f6f8cd1a15cb80826fd9844fd5986cba8a5d4880897d1d0c13` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/phase3_build.txt` | addition | 3013 | `d1764e3bc31c11106ee0c22615a7ace516487965ad2175ed191110dfe2c1e59d` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/phase3_declarations.json` | addition | 176888 | `3b9fe0dcd65a8c6822e31e3ca417986244819212603bea11065bd6a2ec314f20` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/phase3_kernel_audit.txt` | addition | 145389 | `ea006d1894a3352726d4f3a2ace7e4182770190171e652b46c022d60b84b0d9d` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/physical_example_results.json` | addition | 20908 | `fa95ac0e40e041e49ed9ffc85325b9fae642f56f36317a37a9308441aa65d245` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/probes/Phase3AllConstantChecks.lean` | addition | 80668 | `f5b8bdde771f1336d98ebd4a0161810c0bf38042f3f96577b0e919d2acc4b190` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/probes/Phase3StatementChecks.lean` | addition | 60922 | `76cbebc57813ab40afb3e4988e1389ec91f9c403f0db909e783c79f491f91411` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/probes/PreservedArchiveStatementChecks.lean` | addition | 39560 | `c155dab2b11aeb6e7c851bec5956a23c40f05d8588e42e27763e634decb5f770` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/probes/PreservedPhase2AllConstantChecks.lean` | addition | 30490 | `35b9313a1601da691c543699462927dfae8ceb78707053762ccb11a0d2fceecc` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/probes/PreservedPhase2StatementChecks.lean` | addition | 25249 | `041fdd1e0c68c9c6d5158d1b59ed9a4d2f488d65945988fa424d131e8e84b195` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/source_snapshot/TurmiteLean/Phase3/All.lean` | addition | 1007 | `03bc6d930254c54c4b12efffee6d2b0b89d5153c148cd269e8a97bdde3795ed6` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/source_snapshot/TurmiteLean/Phase3/CompanionHypergraph.lean` | addition | 55593 | `f42ef812bcdcec9879cfb192fb681a6e630de83447b6b0afc80c093dbbcad60d` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/source_snapshot/TurmiteLean/Phase3/CompanionIncidence.lean` | addition | 14828 | `4cf0dad3a8c892532db928f13da9bd0d4744b6e60c688d9b69ea9f6748643e7c` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/source_snapshot/TurmiteLean/Phase3/GammaPhysicalExamples.lean` | addition | 34336 | `4ee1f6b165be2c38d2ea0e42f6c525601734ee2e5bf62aaa8f6baa998d4f6844` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/source_snapshot/TurmiteLean/Phase3/GammaPieces.lean` | addition | 23972 | `8c45ffbcf577ed54aaaf4d6b6d44af53e02b309a74252efe62ed64cca6999f45` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/source_snapshot/TurmiteLean/Phase3/GammaReturn.lean` | addition | 13096 | `f3df349da9879c28f5daf2fdd77319633137f1bb3800e56383f736779cf28943` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/source_snapshot/TurmiteLean/Phase3/GammaReturnExamples.lean` | addition | 15701 | `1e7f02e00fea9c05a265e765046b1d3a7a82b7f80fa277b5534cabbfd121b7e0` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/source_snapshot/TurmiteLean/Phase3/GammaReturnFactorisation.lean` | addition | 4513 | `0d7181ec3f9f14c1186abecbe5b391300f2ff53bffb82a52c836c074e74f8974` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/source_snapshot/TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean` | addition | 15251 | `fa7d7ed9ea4e4db984a98b97c0d852e463ea94319fc4788a43e07b174fdfa59a` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/source_snapshot/TurmiteLean/Phase3/GammaReturnOrbitExamples.lean` | addition | 8016 | `bd8c3eae70cb59c567ba31646404db68f9ec383c56bfb3f7b39c6a0a4e1e12af` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/source_snapshot/TurmiteLean/Phase3/GammaReturnOrbits.lean` | addition | 13606 | `4cafb21a0575fccd04b67e521e8a0bde35c10df3aad62a11d1d60a786c91885a` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/source_snapshot/TurmiteLean/Phase3/GammaReturnSupport.lean` | addition | 17307 | `74407554fe88e1afa650c13043ca3bcd18c4a2fab0afbe8cd00b95a5a0d4ad75` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/source_snapshot/TurmiteLean/Phase3/GammaReturnSupportExamples.lean` | addition | 6703 | `084d799ce771f7b831fdd338bdcbd5220d45eabbe7c101af84bddf79b4a26013` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/source_snapshot/TurmiteLean/Phase3/GammaSlotExamples.lean` | addition | 7360 | `eb964589fc0002558770db1783f946e784f7f2d0bb8c07e32cfe70c78e722146` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/source_snapshot/TurmiteLean/Phase3/GammaSlots.lean` | addition | 22006 | `cc8bb63f033f53cd3f5b70788e4f4cb58f3e4ce0dde68954b29a5531be1191ef` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/source_snapshot/TurmiteLean/Phase3/GammaStar.lean` | addition | 9092 | `ac3e92c7b92583b0d016f3c6f48198047df4ecd9fb862ff2b6f156f2c3fdb17a` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/source_snapshot/TurmiteLean/Phase3/GammaStarExamples.lean` | addition | 31721 | `9f38cd7158f0ef1651cb92c4c53395cc3963dedd24cc9f971c438d1acbf846b9` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/source_snapshot/TurmiteLean/Phase3/InteractionBlocks.lean` | addition | 26187 | `18c3941d2f899c71b47721b7f92eca46354ff2f59528ee255fde489b20cf9a9b` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/source_snapshot/TurmiteLean/Phase3/InteractionBlocksExamples.lean` | addition | 27683 | `4411178c5fa15b9499728f041c7c7a50a3be41a67790b4a7ba5f8d05913eac12` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/source_snapshot/TurmiteLean/Phase3/LocalIncidence.lean` | addition | 12950 | `4e00fe3e262cd0db1d9118c680970a6a2952ae4d94881fbd30ebd1cf860e7037` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/source_snapshot/TurmiteLean/Phase3/LocalIncidenceExamples.lean` | addition | 11128 | `775b691b7f75d4e43fb4c8f4980d68124389605356c38f8f03be93a18bcb437b` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/source_snapshot/TurmiteLean/Phase3/RoutingHypergraph.lean` | addition | 14232 | `92d26e04efe7b2e53a59a51b23cfa895385946dbfd0771ee90633e4b2bf1c305` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/source_snapshot/TurmiteLean/Phase3/RoutingHypergraphExamples.lean` | addition | 10351 | `b7e88f4fc0e3c4b6d37c6c9b7a922e8a7e77f45357b28aa2f79fa6c1050232ee` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/source_snapshot/scripts/phase3/verify_D5b5.py` | addition | 14735 | `f5d1cf8c67a549d4fa33e3944b11e57898e9ffd9ad0679c761f9026bce8541f1` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/source_snapshot/scripts/verify_phase3.sh` | addition | 220 | `2ebbdb7260693aa9c1d4777c13d1b0c262d7517dc228ca99fc3ddbaa9e3c4a56` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/verification_summary.json` | addition | 16689 | `3366a7137194620b14541409374f89372a73215c1a6e89d99552118d16620b8a` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/verify_phase3.sh.authorised.diff` | addition | 469 | `71c5992154cd411d65c49e6d9c260bbacd471fe16ec3870318e621cfe7d07c3b` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S1/whitespace_checks.json` | addition | 1300 | `eefe2030ceefbb037d40c30a4a4b4affbe4f35e4a6ea0940e419eed28585bec6` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/All.lean.authorised.diff` | addition | 460 | `ce57f75cfbe2af10c27da26ed16d68e799977116c99f2908a8e4e2c078db8cd6` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/D5b5b_all_constant_statements.txt` | addition | 59983 | `4f6387f9aebc3c90f92429e58f4db083bab8ff6612e49d14d9a2662960a81194` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/D5b5b_declaration_statements.txt` | addition | 48532 | `676ad806f2aa928bcab893fd8f8743c618a3e51aecfb5187806cf275421c1441` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/D5b5b_declarations.json` | addition | 17705 | `7f134601575a3059ce8558924d7165f31c89c47d472fb8703b41567f90eb2a89` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/D5b5b_generated_constants.json` | addition | 1959 | `16c384cccb5aa1bd72a0f49808f2a8f5f1cec61db389b0bb8e75f8d7c3b21d77` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/D5b5b_kernel_audit.txt` | addition | 14512 | `9c91569fe3c38e805ef9218ff51820486602a52415498c67d0032653d884713b` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/D5b5b_theorem_statements.txt` | addition | 38845 | `5fa65d38f119e177e10566bdb4d0fa1c56e35911b779422604cc295d171a0217` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/Phase3AllConstantChecks.txt` | addition | 623952 | `8dccc342d8661440949b10f4cd01d77fc294ff4bb7bb58c83db8e9667f2e285c` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/Phase3StatementChecks.txt` | addition | 489993 | `0711b053d73f01604ad5dd4ee72e4159a28f5600355b839550d204334349ced4` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/PreservedArchiveStatementChecks.txt` | addition | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/PreservedPhase2AllConstantChecks.txt` | addition | 208152 | `3673e9712dce28fc6ad586678507055e3feb2da682913ae6cd7a0472a5504da7` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/PreservedPhase2StatementChecks.txt` | addition | 181685 | `d333e17ee4b86a785ec5a2a2a4e4673a8096b9df2cc3f735b0b079179670d029` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/ArchiveStatementChecks.lean` | addition | 39603 | `79ce3d27b3855ab980babd71c5373cc62fe16327ca8f4c10e6f08f741035f2d5` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/ArchiveStatementChecks.txt` | addition | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/Phase2AllConstantChecks.lean` | addition | 30533 | `359b609335b73315d8ebde8a7e78baa150c6c7f931f3462f16089fb14723ed4c` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/Phase2AllConstantChecks.txt` | addition | 208152 | `3673e9712dce28fc6ad586678507055e3feb2da682913ae6cd7a0472a5504da7` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/Phase2StatementChecks.lean` | addition | 25292 | `f795f515a62ab38aacf493c105b7428572d8bfb16383f04823174d036fc186cb` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/Phase2StatementChecks.txt` | addition | 181685 | `d333e17ee4b86a785ec5a2a2a4e4673a8096b9df2cc3f735b0b079179670d029` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/aggregate_build.txt` | addition | 40 | `4681a08273185295e24199796e9ac24ff6b51ad79e6303cff0ccd142e5477488` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/archived_build.txt` | addition | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/archived_kernel_audit.txt` | addition | 134964 | `efd742fc8d5eb637230020b10c97e7aaf91aa778d683381bd99aeb418eba68d5` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/archived_milestone_preservation.txt` | addition | 80 | `247e6b0f93a9055ce9a21ee772f7ec2b783013ef105bfc2b9fb029be1ce3d610` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/archived_statement_checks.txt` | addition | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/combined_kernel_audit.txt` | addition | 191333 | `b10c561352ad35436b80a21f251c073c5eef2538344e369d4cd253ade9f390ef` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_AffectedPartition.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_AlternatingGraph.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_Basic.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_BoundingBox.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_BoundingBoxCounterexamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_BoundingBoxExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_BoundingBoxReconstruction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_ComponentCardinality.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_Examples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_ExchangedArcGeometry.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_ExchangedCells.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_FiniteCardinality.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_FiniteCycles.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_GeometricExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_GeometricSkeleton.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_GeometricSupport.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_JoinSplitExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_JoinSplitIdentity.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_Lattice.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_LocalSurgery.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_Matching.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_OrbitCorrespondence.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_Phase2_All.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_Phase2_CurrentPermutation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_Phase2_EntryPorts.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBox.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBoxExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_Phase2_IntervalGeometry.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_Phase2_IntervalSupportReconstruction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitch.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitchExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstruction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstructionExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_Phase2_SegmentPermutation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_Phase2_SwitchCompatibility.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_Phase2_SwitchFactorisation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_ReconstructionBijection.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_ReconstructionConnectivity.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_ReconstructionExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_SegmentExtraction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_SegmentGeometry.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_SequentialRepairing.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_SurgeryComputation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_TilingConnectivity.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_TruchetOrientation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_TruchetTiles.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_UnaffectedComponents.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/lake_version.txt` | addition | 53 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/lean_version.txt` | addition | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/verification_summary.json` | addition | 32196 | `1e55ecc72f4eb52158265b8ebb1a1ca7bd80b6764b475d539195c7015721f100` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/archive_readonly_verification.txt` | addition | 2259 | `f92918f6f5fbb7454ce27a22ffdeb4c648738c4e7da0b17c06ca53ad5dad1409` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/authorised_update_results.json` | addition | 440 | `4bc955dcb7b7e06551b91f564c661d4920fede12e5e9fc6a8fec68c65a468189` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/combined_kernel_audit.txt` | addition | 342449 | `fc4e0eac1fbe1889d82fe1c6c8c2ee95810af920273fa49fb5fb063a8afcd636` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/compile_All.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/compile_CompanionHypergraph.txt` | addition | 698 | `90f773cc39e3500d66e8c9bfa73f7c4d7975fd65d54c6ff53f584bef5565b9cf` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/compile_CompanionIncidence.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/compile_GammaPhysicalExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/compile_GammaPieces.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/compile_GammaReturn.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/compile_GammaReturnBoundingBox.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/compile_GammaReturnBoxExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/compile_GammaReturnExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/compile_GammaReturnFactorisation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/compile_GammaReturnFactorisationExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/compile_GammaReturnOrbitExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/compile_GammaReturnOrbits.txt` | addition | 460 | `ed650cac294fbef4772910762c70c411fc015fd8dde994a0147af600f04a2f76` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/compile_GammaReturnSupport.txt` | addition | 117 | `175511cbf3b5ddc10a40f9328e0f82747168fea4968d9e14b13d21b04cc90abb` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/compile_GammaReturnSupportExamples.txt` | addition | 492 | `d7cd68bd8d47744489ff42c5d53b6422ab9b86e04dec1d992b17b18987a921db` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/compile_GammaSlotExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/compile_GammaSlots.txt` | addition | 862 | `e17f3296b317cde1972b99ab354305199b06a02b70c1ccd83a24d5f6c48d8b46` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/compile_GammaStar.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/compile_GammaStarExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/compile_InteractionBlocks.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/compile_InteractionBlocksExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/compile_LocalIncidence.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/compile_LocalIncidenceExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/compile_RoutingHypergraph.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/compile_RoutingHypergraphExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/lake_build.txt` | addition | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/lake_version.txt` | addition | 53 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/lean_version.txt` | addition | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/output_hashes.json` | addition | 17378 | `e4b8251039a7765d3fa3e20835500fc3e582f1f4b239700636a3db9fc0389a90` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/phase3_build.txt` | addition | 3013 | `dba15df57cbd1bb59eb9dd4cada4093ee23bd12c72b3ac89898a55eddce24d19` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/phase3_declarations.json` | addition | 183935 | `8b3b3b2d88ba98db8bae683a104d2badb8ddd69768a602e3c57fd7542e35624c` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/phase3_kernel_audit.txt` | addition | 151116 | `500cfc9ba28eb70677dc15ed75b3e68a7588cd55709b8fb4abb16ba68bb60574` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/physical_example_results.json` | addition | 36647 | `be68a202de5bf1469906f9d8364b8a6d59b2b1a05e1cd30e4b746f9478030591` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/probes/Phase3AllConstantChecks.lean` | addition | 83967 | `a45f5877dbf1155dcc9c3ac65212222e29e0b35c4649ba45dbe2277776902f39` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/probes/Phase3StatementChecks.lean` | addition | 63254 | `d9df3bec0706e6d89a18fc03c5210295a4542af3a7e018f6fd1169ea1e7c511c` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/probes/PreservedArchiveStatementChecks.lean` | addition | 39560 | `c155dab2b11aeb6e7c851bec5956a23c40f05d8588e42e27763e634decb5f770` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/probes/PreservedPhase2AllConstantChecks.lean` | addition | 30490 | `35b9313a1601da691c543699462927dfae8ceb78707053762ccb11a0d2fceecc` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/probes/PreservedPhase2StatementChecks.lean` | addition | 25249 | `041fdd1e0c68c9c6d5158d1b59ed9a4d2f488d65945988fa424d131e8e84b195` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/source_snapshot/TurmiteLean/Phase3/All.lean` | addition | 1105 | `422466e92877f01d3c55e2b547c13880820b0d43712e3677c552dc5c3744153e` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/source_snapshot/TurmiteLean/Phase3/CompanionHypergraph.lean` | addition | 55593 | `f42ef812bcdcec9879cfb192fb681a6e630de83447b6b0afc80c093dbbcad60d` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/source_snapshot/TurmiteLean/Phase3/CompanionIncidence.lean` | addition | 14828 | `4cf0dad3a8c892532db928f13da9bd0d4744b6e60c688d9b69ea9f6748643e7c` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/source_snapshot/TurmiteLean/Phase3/GammaPhysicalExamples.lean` | addition | 34336 | `4ee1f6b165be2c38d2ea0e42f6c525601734ee2e5bf62aaa8f6baa998d4f6844` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/source_snapshot/TurmiteLean/Phase3/GammaPieces.lean` | addition | 23972 | `8c45ffbcf577ed54aaaf4d6b6d44af53e02b309a74252efe62ed64cca6999f45` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/source_snapshot/TurmiteLean/Phase3/GammaReturn.lean` | addition | 13096 | `f3df349da9879c28f5daf2fdd77319633137f1bb3800e56383f736779cf28943` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/source_snapshot/TurmiteLean/Phase3/GammaReturnBoundingBox.lean` | addition | 9970 | `a6068e4105768e93c89db4dad0b10b89af011251579279852e9b4b2632abc158` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/source_snapshot/TurmiteLean/Phase3/GammaReturnBoxExamples.lean` | addition | 6591 | `3de2a010c1651474a8e86bd99fd047365d0eeded102af660f390f990548e18a2` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/source_snapshot/TurmiteLean/Phase3/GammaReturnExamples.lean` | addition | 15701 | `1e7f02e00fea9c05a265e765046b1d3a7a82b7f80fa277b5534cabbfd121b7e0` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/source_snapshot/TurmiteLean/Phase3/GammaReturnFactorisation.lean` | addition | 4513 | `0d7181ec3f9f14c1186abecbe5b391300f2ff53bffb82a52c836c074e74f8974` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/source_snapshot/TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean` | addition | 15251 | `fa7d7ed9ea4e4db984a98b97c0d852e463ea94319fc4788a43e07b174fdfa59a` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/source_snapshot/TurmiteLean/Phase3/GammaReturnOrbitExamples.lean` | addition | 8016 | `bd8c3eae70cb59c567ba31646404db68f9ec383c56bfb3f7b39c6a0a4e1e12af` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/source_snapshot/TurmiteLean/Phase3/GammaReturnOrbits.lean` | addition | 13606 | `4cafb21a0575fccd04b67e521e8a0bde35c10df3aad62a11d1d60a786c91885a` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/source_snapshot/TurmiteLean/Phase3/GammaReturnSupport.lean` | addition | 17307 | `74407554fe88e1afa650c13043ca3bcd18c4a2fab0afbe8cd00b95a5a0d4ad75` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/source_snapshot/TurmiteLean/Phase3/GammaReturnSupportExamples.lean` | addition | 6703 | `084d799ce771f7b831fdd338bdcbd5220d45eabbe7c101af84bddf79b4a26013` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/source_snapshot/TurmiteLean/Phase3/GammaSlotExamples.lean` | addition | 7360 | `eb964589fc0002558770db1783f946e784f7f2d0bb8c07e32cfe70c78e722146` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/source_snapshot/TurmiteLean/Phase3/GammaSlots.lean` | addition | 22006 | `cc8bb63f033f53cd3f5b70788e4f4cb58f3e4ce0dde68954b29a5531be1191ef` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/source_snapshot/TurmiteLean/Phase3/GammaStar.lean` | addition | 9092 | `ac3e92c7b92583b0d016f3c6f48198047df4ecd9fb862ff2b6f156f2c3fdb17a` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/source_snapshot/TurmiteLean/Phase3/GammaStarExamples.lean` | addition | 31721 | `9f38cd7158f0ef1651cb92c4c53395cc3963dedd24cc9f971c438d1acbf846b9` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/source_snapshot/TurmiteLean/Phase3/InteractionBlocks.lean` | addition | 26187 | `18c3941d2f899c71b47721b7f92eca46354ff2f59528ee255fde489b20cf9a9b` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/source_snapshot/TurmiteLean/Phase3/InteractionBlocksExamples.lean` | addition | 27683 | `4411178c5fa15b9499728f041c7c7a50a3be41a67790b4a7ba5f8d05913eac12` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/source_snapshot/TurmiteLean/Phase3/LocalIncidence.lean` | addition | 12950 | `4e00fe3e262cd0db1d9118c680970a6a2952ae4d94881fbd30ebd1cf860e7037` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/source_snapshot/TurmiteLean/Phase3/LocalIncidenceExamples.lean` | addition | 11128 | `775b691b7f75d4e43fb4c8f4980d68124389605356c38f8f03be93a18bcb437b` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/source_snapshot/TurmiteLean/Phase3/RoutingHypergraph.lean` | addition | 14232 | `92d26e04efe7b2e53a59a51b23cfa895385946dbfd0771ee90633e4b2bf1c305` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/source_snapshot/TurmiteLean/Phase3/RoutingHypergraphExamples.lean` | addition | 10351 | `b7e88f4fc0e3c4b6d37c6c9b7a922e8a7e77f45357b28aa2f79fa6c1050232ee` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/source_snapshot/scripts/phase3/verify_D5b5.py` | addition | 14931 | `c8c6c939ee109ecccf3fff874cf5b96fa4d0c3a4ba18b480076aead9b5d66929` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/source_snapshot/scripts/verify_phase3.sh` | addition | 220 | `2ebbdb7260693aa9c1d4777c13d1b0c262d7517dc228ca99fc3ddbaa9e3c4a56` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/verification_summary.json` | addition | 17739 | `5b68e4db91b74c346f11ac95a0d8a760bdca69458316db714adcd0aa158228c4` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/verify_phase3.sh.authorised.diff` | addition | 469 | `f39faadaaddf3d5d85d63233af9b4165b9909ffc93dd70ed6505c92d4c7f5b91` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S2/whitespace_checks.json` | addition | 1408 | `9cd48c5077b0279b80d1252b86b00f34590581a17a6dfef6216dfec2ef82cad8` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/All.lean.authorised.diff` | addition | 556 | `386a2bd31e42d01481f1e88bc7a452261cae7e1dcd11fdca105dbc91cae96d37` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/D5b5b_all_constant_statements.txt` | addition | 73690 | `15be5b38a01c65b4eb161117072bc3f42f842b1f2b3591715f7f788eed6814f7` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/D5b5b_declaration_statements.txt` | addition | 62083 | `50b89fb802c10a5cd3bbf6a4939d62021050b23d2d7c2bdd9166b76bba64d3cf` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/D5b5b_declarations.json` | addition | 21159 | `aa40c5ed5eca3fc61b9a9475a1ae6aab081b0e438f2a7520dcb68fe9451bfc8e` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/D5b5b_generated_constants.json` | addition | 2103 | `314af74802af80a8232b20efab7e32d3cf21249480cfb2debcef06b46c4a04b3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/D5b5b_kernel_audit.txt` | addition | 16929 | `3eeacb169daff5e6407f07cb52fb109d89dff7da06b066e0ce2fdb097403aa34` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/D5b5b_theorem_statements.txt` | addition | 51818 | `305b2f31653a682faab3c621d2af3e604b9d1e6ef957afd999dbc67a5020a619` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/Phase3AllConstantChecks.txt` | addition | 637659 | `663ecfbf39e686a5e3057571c5874f5c7e17dd2d5eed6e2fb16eb8c6cb0c69e7` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/Phase3StatementChecks.txt` | addition | 503544 | `1270f399b51a56126256be8ef6136bda36ede289cf46190856f679d862233b12` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/PreservedArchiveStatementChecks.txt` | addition | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/PreservedPhase2AllConstantChecks.txt` | addition | 208152 | `3673e9712dce28fc6ad586678507055e3feb2da682913ae6cd7a0472a5504da7` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/PreservedPhase2StatementChecks.txt` | addition | 181685 | `d333e17ee4b86a785ec5a2a2a4e4673a8096b9df2cc3f735b0b079179670d029` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/ArchiveStatementChecks.lean` | addition | 39603 | `79ce3d27b3855ab980babd71c5373cc62fe16327ca8f4c10e6f08f741035f2d5` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/ArchiveStatementChecks.txt` | addition | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/Phase2AllConstantChecks.lean` | addition | 30533 | `359b609335b73315d8ebde8a7e78baa150c6c7f931f3462f16089fb14723ed4c` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/Phase2AllConstantChecks.txt` | addition | 208152 | `3673e9712dce28fc6ad586678507055e3feb2da682913ae6cd7a0472a5504da7` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/Phase2StatementChecks.lean` | addition | 25292 | `f795f515a62ab38aacf493c105b7428572d8bfb16383f04823174d036fc186cb` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/Phase2StatementChecks.txt` | addition | 181685 | `d333e17ee4b86a785ec5a2a2a4e4673a8096b9df2cc3f735b0b079179670d029` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/aggregate_build.txt` | addition | 40 | `4681a08273185295e24199796e9ac24ff6b51ad79e6303cff0ccd142e5477488` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/archived_build.txt` | addition | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/archived_kernel_audit.txt` | addition | 134964 | `efd742fc8d5eb637230020b10c97e7aaf91aa778d683381bd99aeb418eba68d5` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/archived_milestone_preservation.txt` | addition | 80 | `247e6b0f93a9055ce9a21ee772f7ec2b783013ef105bfc2b9fb029be1ce3d610` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/archived_statement_checks.txt` | addition | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/combined_kernel_audit.txt` | addition | 191333 | `b10c561352ad35436b80a21f251c073c5eef2538344e369d4cd253ade9f390ef` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_AffectedPartition.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_AlternatingGraph.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_Basic.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_BoundingBox.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_BoundingBoxCounterexamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_BoundingBoxExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_BoundingBoxReconstruction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_ComponentCardinality.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_Examples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_ExchangedArcGeometry.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_ExchangedCells.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_FiniteCardinality.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_FiniteCycles.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_GeometricExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_GeometricSkeleton.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_GeometricSupport.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_JoinSplitExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_JoinSplitIdentity.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_Lattice.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_LocalSurgery.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_Matching.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_OrbitCorrespondence.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_Phase2_All.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_Phase2_CurrentPermutation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_Phase2_EntryPorts.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBox.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBoxExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_Phase2_IntervalGeometry.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_Phase2_IntervalSupportReconstruction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitch.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitchExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstruction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstructionExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_Phase2_SegmentPermutation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_Phase2_SwitchCompatibility.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_Phase2_SwitchFactorisation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_ReconstructionBijection.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_ReconstructionConnectivity.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_ReconstructionExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_SegmentExtraction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_SegmentGeometry.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_SequentialRepairing.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_SurgeryComputation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_TilingConnectivity.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_TruchetOrientation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_TruchetTiles.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_UnaffectedComponents.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/lake_version.txt` | addition | 53 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/lean_version.txt` | addition | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/verification_summary.json` | addition | 32197 | `29a8ffd2c72dc5f0ee8403c78df3c7bb035b966db54483fd849bce11aa980d5f` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/archive_readonly_verification.txt` | addition | 2259 | `f92918f6f5fbb7454ce27a22ffdeb4c648738c4e7da0b17c06ca53ad5dad1409` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/authorised_update_results.json` | addition | 440 | `e5296ab3aecafbce2232960ec6bfa6d3892cb709c5fc4b021e934137fd910ba1` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/combined_kernel_audit.txt` | addition | 344866 | `51c78b133a6db6f2bb6796c5920c755f7d3e5bd1438163943f1ceb7d3ebae7bf` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/compile_All.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/compile_CompanionHypergraph.txt` | addition | 698 | `90f773cc39e3500d66e8c9bfa73f7c4d7975fd65d54c6ff53f584bef5565b9cf` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/compile_CompanionIncidence.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/compile_GammaFlankingBounds.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/compile_GammaFlankingExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/compile_GammaPhysicalExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/compile_GammaPieces.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/compile_GammaReturn.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/compile_GammaReturnBoundingBox.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/compile_GammaReturnBoxExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/compile_GammaReturnExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/compile_GammaReturnFactorisation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/compile_GammaReturnFactorisationExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/compile_GammaReturnOrbitExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/compile_GammaReturnOrbits.txt` | addition | 460 | `ed650cac294fbef4772910762c70c411fc015fd8dde994a0147af600f04a2f76` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/compile_GammaReturnSupport.txt` | addition | 117 | `175511cbf3b5ddc10a40f9328e0f82747168fea4968d9e14b13d21b04cc90abb` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/compile_GammaReturnSupportExamples.txt` | addition | 492 | `d7cd68bd8d47744489ff42c5d53b6422ab9b86e04dec1d992b17b18987a921db` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/compile_GammaSlotExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/compile_GammaSlots.txt` | addition | 862 | `e17f3296b317cde1972b99ab354305199b06a02b70c1ccd83a24d5f6c48d8b46` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/compile_GammaStar.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/compile_GammaStarExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/compile_InteractionBlocks.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/compile_InteractionBlocksExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/compile_LocalIncidence.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/compile_LocalIncidenceExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/compile_RoutingHypergraph.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/compile_RoutingHypergraphExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/lake_build.txt` | addition | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/lake_version.txt` | addition | 53 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/lean_version.txt` | addition | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/output_hashes.json` | addition | 17858 | `3c3c32660b1dcec5e37b238c1ff2a46c979da51b5929120fe9e91a637521e0af` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/phase3_build.txt` | addition | 3013 | `6cf3b71a41e573e1be226859d85e8f0752bf795db63ef18a226e6fb9e7363eb4` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/phase3_declarations.json` | addition | 187389 | `73ebb8226a35675c58934e4fea020bf9d4968f570e63e36578e719bff3081619` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/phase3_kernel_audit.txt` | addition | 153533 | `ed372d2ee59e0fde782717eb2a221b8ebd7f8529e4c7fc10a123ea20eaa60a1e` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/physical_example_results.json` | addition | 55953 | `d1f28bd88c3dec2ea0bc9d87f2e6aec3d236b05d0a5e7d6b35bade6de5101576` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/probes/Phase3AllConstantChecks.lean` | addition | 85305 | `a9c95bf0218c5e77bdfc7b853c71ae2f25124ab5414fce8cfbed6fadc6369853` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/probes/Phase3StatementChecks.lean` | addition | 64442 | `76513427aba893546e1a8ec906347b77df59eaaf17cd479c6ff476fc44084dc2` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/probes/PreservedArchiveStatementChecks.lean` | addition | 39560 | `c155dab2b11aeb6e7c851bec5956a23c40f05d8588e42e27763e634decb5f770` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/probes/PreservedPhase2AllConstantChecks.lean` | addition | 30490 | `35b9313a1601da691c543699462927dfae8ceb78707053762ccb11a0d2fceecc` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/probes/PreservedPhase2StatementChecks.lean` | addition | 25249 | `041fdd1e0c68c9c6d5158d1b59ed9a4d2f488d65945988fa424d131e8e84b195` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/source_snapshot/TurmiteLean/Phase3/All.lean` | addition | 1199 | `a001e3bd194f5f3c3115afee415bf3c20962445f17c3deb2871f475a61e7f9ed` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/source_snapshot/TurmiteLean/Phase3/CompanionHypergraph.lean` | addition | 55593 | `f42ef812bcdcec9879cfb192fb681a6e630de83447b6b0afc80c093dbbcad60d` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/source_snapshot/TurmiteLean/Phase3/CompanionIncidence.lean` | addition | 14828 | `4cf0dad3a8c892532db928f13da9bd0d4744b6e60c688d9b69ea9f6748643e7c` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/source_snapshot/TurmiteLean/Phase3/GammaFlankingBounds.lean` | addition | 4291 | `fe6755dcd435bf010ba7481918fef05fadbf7d144f2fda05f4e3cca5b40277a9` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/source_snapshot/TurmiteLean/Phase3/GammaFlankingExamples.lean` | addition | 5802 | `52dabf89ce3d5e311918de087913de292a0d448c9a27a753805fa7335a5b3990` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/source_snapshot/TurmiteLean/Phase3/GammaPhysicalExamples.lean` | addition | 34336 | `4ee1f6b165be2c38d2ea0e42f6c525601734ee2e5bf62aaa8f6baa998d4f6844` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/source_snapshot/TurmiteLean/Phase3/GammaPieces.lean` | addition | 23972 | `8c45ffbcf577ed54aaaf4d6b6d44af53e02b309a74252efe62ed64cca6999f45` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/source_snapshot/TurmiteLean/Phase3/GammaReturn.lean` | addition | 13096 | `f3df349da9879c28f5daf2fdd77319633137f1bb3800e56383f736779cf28943` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/source_snapshot/TurmiteLean/Phase3/GammaReturnBoundingBox.lean` | addition | 9970 | `a6068e4105768e93c89db4dad0b10b89af011251579279852e9b4b2632abc158` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/source_snapshot/TurmiteLean/Phase3/GammaReturnBoxExamples.lean` | addition | 6591 | `3de2a010c1651474a8e86bd99fd047365d0eeded102af660f390f990548e18a2` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/source_snapshot/TurmiteLean/Phase3/GammaReturnExamples.lean` | addition | 15701 | `1e7f02e00fea9c05a265e765046b1d3a7a82b7f80fa277b5534cabbfd121b7e0` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/source_snapshot/TurmiteLean/Phase3/GammaReturnFactorisation.lean` | addition | 4513 | `0d7181ec3f9f14c1186abecbe5b391300f2ff53bffb82a52c836c074e74f8974` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/source_snapshot/TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean` | addition | 15251 | `fa7d7ed9ea4e4db984a98b97c0d852e463ea94319fc4788a43e07b174fdfa59a` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/source_snapshot/TurmiteLean/Phase3/GammaReturnOrbitExamples.lean` | addition | 8016 | `bd8c3eae70cb59c567ba31646404db68f9ec383c56bfb3f7b39c6a0a4e1e12af` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/source_snapshot/TurmiteLean/Phase3/GammaReturnOrbits.lean` | addition | 13606 | `4cafb21a0575fccd04b67e521e8a0bde35c10df3aad62a11d1d60a786c91885a` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/source_snapshot/TurmiteLean/Phase3/GammaReturnSupport.lean` | addition | 17307 | `74407554fe88e1afa650c13043ca3bcd18c4a2fab0afbe8cd00b95a5a0d4ad75` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/source_snapshot/TurmiteLean/Phase3/GammaReturnSupportExamples.lean` | addition | 6703 | `084d799ce771f7b831fdd338bdcbd5220d45eabbe7c101af84bddf79b4a26013` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/source_snapshot/TurmiteLean/Phase3/GammaSlotExamples.lean` | addition | 7360 | `eb964589fc0002558770db1783f946e784f7f2d0bb8c07e32cfe70c78e722146` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/source_snapshot/TurmiteLean/Phase3/GammaSlots.lean` | addition | 22006 | `cc8bb63f033f53cd3f5b70788e4f4cb58f3e4ce0dde68954b29a5531be1191ef` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/source_snapshot/TurmiteLean/Phase3/GammaStar.lean` | addition | 9092 | `ac3e92c7b92583b0d016f3c6f48198047df4ecd9fb862ff2b6f156f2c3fdb17a` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/source_snapshot/TurmiteLean/Phase3/GammaStarExamples.lean` | addition | 31721 | `9f38cd7158f0ef1651cb92c4c53395cc3963dedd24cc9f971c438d1acbf846b9` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/source_snapshot/TurmiteLean/Phase3/InteractionBlocks.lean` | addition | 26187 | `18c3941d2f899c71b47721b7f92eca46354ff2f59528ee255fde489b20cf9a9b` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/source_snapshot/TurmiteLean/Phase3/InteractionBlocksExamples.lean` | addition | 27683 | `4411178c5fa15b9499728f041c7c7a50a3be41a67790b4a7ba5f8d05913eac12` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/source_snapshot/TurmiteLean/Phase3/LocalIncidence.lean` | addition | 12950 | `4e00fe3e262cd0db1d9118c680970a6a2952ae4d94881fbd30ebd1cf860e7037` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/source_snapshot/TurmiteLean/Phase3/LocalIncidenceExamples.lean` | addition | 11128 | `775b691b7f75d4e43fb4c8f4980d68124389605356c38f8f03be93a18bcb437b` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/source_snapshot/TurmiteLean/Phase3/RoutingHypergraph.lean` | addition | 14232 | `92d26e04efe7b2e53a59a51b23cfa895385946dbfd0771ee90633e4b2bf1c305` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/source_snapshot/TurmiteLean/Phase3/RoutingHypergraphExamples.lean` | addition | 10351 | `b7e88f4fc0e3c4b6d37c6c9b7a922e8a7e77f45357b28aa2f79fa6c1050232ee` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/source_snapshot/scripts/phase3/verify_D5b5.py` | addition | 15172 | `2c43f4b420a638b2d46e80620be7a4b94684ff99a22401c1bd4c63a719fa4871` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/source_snapshot/scripts/verify_phase3.sh` | addition | 220 | `2ebbdb7260693aa9c1d4777c13d1b0c262d7517dc228ca99fc3ddbaa9e3c4a56` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/verification_summary.json` | addition | 18737 | `b548659299f34dbd56cae58bbb7f7f971062aed8473569eebfb20cc7fadfc6ae` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/verify_phase3.sh.authorised.diff` | addition | 469 | `1bc770f738d9cf2d329998ca0233c4c4cb583cde8113d5df07b4e16d935e45ed` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S3/whitespace_checks.json` | addition | 1512 | `28ea333ad8577f88b13c2d5ce38893297ddba65504caec39ad806a7d43267c34` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/D5b5b_declaration_statements.txt` | addition | 88404 | `992ed954fac916552cde65f4b1bc43a4e08a645ca0568f16d493744643da6ff4` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/D5b5b_declarations.json` | addition | 32554 | `337145e2ed3d64577cf9e430714447509643264ba2f0c7456d69d6d0c380360c` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/D5b5b_theorem_statements.txt` | addition | 76567 | `ba8ce48b9bb6a098848cd8d85f9313408d58b17ca6b7e9a62b5bcbc523e98c81` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/Phase3StatementChecks.txt` | addition | 529865 | `5dbd680deaa609c3aa23fb6b63a8c59543cdb39a244a2ef73482d73bb9acc2f6` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/combined_kernel_audit.txt` | addition | 355480 | `a8ea0a9991f2d496eec20910b45a227467393b0ccba83769ce3835bd823a79bb` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/compile_All.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/compile_CompanionHypergraph.txt` | addition | 698 | `90f773cc39e3500d66e8c9bfa73f7c4d7975fd65d54c6ff53f584bef5565b9cf` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/compile_CompanionIncidence.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/compile_GammaFlankingBounds.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/compile_GammaFlankingExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/compile_GammaGrowthBinExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/compile_GammaGrowthBins.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/compile_GammaPhysicalExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/compile_GammaPieces.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/compile_GammaReturn.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/compile_GammaReturnBoundingBox.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/compile_GammaReturnBoxExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/compile_GammaReturnExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/compile_GammaReturnFactorisation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/compile_GammaReturnFactorisationExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/compile_GammaReturnOrbitExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/compile_GammaReturnOrbits.txt` | addition | 460 | `ed650cac294fbef4772910762c70c411fc015fd8dde994a0147af600f04a2f76` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/compile_GammaReturnSupport.txt` | addition | 117 | `175511cbf3b5ddc10a40f9328e0f82747168fea4968d9e14b13d21b04cc90abb` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/compile_GammaReturnSupportExamples.txt` | addition | 492 | `d7cd68bd8d47744489ff42c5d53b6422ab9b86e04dec1d992b17b18987a921db` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/compile_GammaSlotExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/compile_GammaSlots.txt` | addition | 862 | `e17f3296b317cde1972b99ab354305199b06a02b70c1ccd83a24d5f6c48d8b46` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/compile_GammaStar.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/compile_GammaStarExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/compile_InteractionBlocks.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/compile_InteractionBlocksExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/compile_LocalIncidence.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/compile_LocalIncidenceExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/compile_RoutingHypergraph.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/compile_RoutingHypergraphExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/lake_build.txt` | addition | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/lake_version.txt` | addition | 53 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/lean_version.txt` | addition | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/phase3_build.txt` | addition | 3013 | `b3788a9c654456292abb903e25d7b9a427c06b5fb5ba2871fdff3fd6c58dbdbc` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/phase3_declarations.json` | addition | 198784 | `d1355aa004c11886d866ab99ff67ea0a3632a0db360428d0b6fee8e403fbb4ad` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/probes/Phase3StatementChecks.lean` | addition | 68323 | `fcfb9d4bc8808c6f4c1d10b1c19f51bb300ec3bbdf4bc3b32bf92f277c8addc0` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/TurmiteLean/Phase3/All.lean` | addition | 1290 | `dd9c11dcefadbba721e75f52fa6f46601f60579b7906f39ffd432b8c2c5b084b` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/TurmiteLean/Phase3/CompanionHypergraph.lean` | addition | 55593 | `f42ef812bcdcec9879cfb192fb681a6e630de83447b6b0afc80c093dbbcad60d` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/TurmiteLean/Phase3/CompanionIncidence.lean` | addition | 14828 | `4cf0dad3a8c892532db928f13da9bd0d4744b6e60c688d9b69ea9f6748643e7c` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/TurmiteLean/Phase3/GammaFlankingBounds.lean` | addition | 4291 | `fe6755dcd435bf010ba7481918fef05fadbf7d144f2fda05f4e3cca5b40277a9` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/TurmiteLean/Phase3/GammaFlankingExamples.lean` | addition | 5802 | `52dabf89ce3d5e311918de087913de292a0d448c9a27a753805fa7335a5b3990` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/TurmiteLean/Phase3/GammaGrowthBinExamples.lean` | addition | 12919 | `b0303080219893f540534a655dc2571f699b7a2b6e49d854c05332efb801bd3d` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/TurmiteLean/Phase3/GammaGrowthBins.lean` | addition | 9842 | `6540001b5e0aebca96e2ef67f551fe8789e35563729eff7939c479ccd1f702e4` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/TurmiteLean/Phase3/GammaPhysicalExamples.lean` | addition | 34336 | `4ee1f6b165be2c38d2ea0e42f6c525601734ee2e5bf62aaa8f6baa998d4f6844` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/TurmiteLean/Phase3/GammaPieces.lean` | addition | 23972 | `8c45ffbcf577ed54aaaf4d6b6d44af53e02b309a74252efe62ed64cca6999f45` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/TurmiteLean/Phase3/GammaReturn.lean` | addition | 13096 | `f3df349da9879c28f5daf2fdd77319633137f1bb3800e56383f736779cf28943` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/TurmiteLean/Phase3/GammaReturnBoundingBox.lean` | addition | 9970 | `a6068e4105768e93c89db4dad0b10b89af011251579279852e9b4b2632abc158` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/TurmiteLean/Phase3/GammaReturnBoxExamples.lean` | addition | 6591 | `3de2a010c1651474a8e86bd99fd047365d0eeded102af660f390f990548e18a2` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/TurmiteLean/Phase3/GammaReturnExamples.lean` | addition | 15701 | `1e7f02e00fea9c05a265e765046b1d3a7a82b7f80fa277b5534cabbfd121b7e0` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/TurmiteLean/Phase3/GammaReturnFactorisation.lean` | addition | 4513 | `0d7181ec3f9f14c1186abecbe5b391300f2ff53bffb82a52c836c074e74f8974` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean` | addition | 15251 | `fa7d7ed9ea4e4db984a98b97c0d852e463ea94319fc4788a43e07b174fdfa59a` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/TurmiteLean/Phase3/GammaReturnOrbitExamples.lean` | addition | 8016 | `bd8c3eae70cb59c567ba31646404db68f9ec383c56bfb3f7b39c6a0a4e1e12af` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/TurmiteLean/Phase3/GammaReturnOrbits.lean` | addition | 13606 | `4cafb21a0575fccd04b67e521e8a0bde35c10df3aad62a11d1d60a786c91885a` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/TurmiteLean/Phase3/GammaReturnSupport.lean` | addition | 17307 | `74407554fe88e1afa650c13043ca3bcd18c4a2fab0afbe8cd00b95a5a0d4ad75` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/TurmiteLean/Phase3/GammaReturnSupportExamples.lean` | addition | 6703 | `084d799ce771f7b831fdd338bdcbd5220d45eabbe7c101af84bddf79b4a26013` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/TurmiteLean/Phase3/GammaSlotExamples.lean` | addition | 7360 | `eb964589fc0002558770db1783f946e784f7f2d0bb8c07e32cfe70c78e722146` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/TurmiteLean/Phase3/GammaSlots.lean` | addition | 22006 | `cc8bb63f033f53cd3f5b70788e4f4cb58f3e4ce0dde68954b29a5531be1191ef` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/TurmiteLean/Phase3/GammaStar.lean` | addition | 9092 | `ac3e92c7b92583b0d016f3c6f48198047df4ecd9fb862ff2b6f156f2c3fdb17a` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/TurmiteLean/Phase3/GammaStarExamples.lean` | addition | 31721 | `9f38cd7158f0ef1651cb92c4c53395cc3963dedd24cc9f971c438d1acbf846b9` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/TurmiteLean/Phase3/InteractionBlocks.lean` | addition | 26187 | `18c3941d2f899c71b47721b7f92eca46354ff2f59528ee255fde489b20cf9a9b` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/TurmiteLean/Phase3/InteractionBlocksExamples.lean` | addition | 27683 | `4411178c5fa15b9499728f041c7c7a50a3be41a67790b4a7ba5f8d05913eac12` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/TurmiteLean/Phase3/LocalIncidence.lean` | addition | 12950 | `4e00fe3e262cd0db1d9118c680970a6a2952ae4d94881fbd30ebd1cf860e7037` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/TurmiteLean/Phase3/LocalIncidenceExamples.lean` | addition | 11128 | `775b691b7f75d4e43fb4c8f4980d68124389605356c38f8f03be93a18bcb437b` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/TurmiteLean/Phase3/RoutingHypergraph.lean` | addition | 14232 | `92d26e04efe7b2e53a59a51b23cfa895385946dbfd0771ee90633e4b2bf1c305` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/TurmiteLean/Phase3/RoutingHypergraphExamples.lean` | addition | 10351 | `b7e88f4fc0e3c4b6d37c6c9b7a922e8a7e77f45357b28aa2f79fa6c1050232ee` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/scripts/phase3/verify_D5b5.py` | addition | 15739 | `ef9d37545ccd7f7f8f4cc7069fbaf81ed2be3f11b7adfb326fc153127456efd4` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/scripts/verify_phase3.sh` | addition | 220 | `2ebbdb7260693aa9c1d4777c13d1b0c262d7517dc228ca99fc3ddbaa9e3c4a56` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4/verification_summary.json` | addition | 13120 | `3bd948780cfd5cce38c82fd26c315f4d60b8cbccb30902f4078c4eb632689570` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/All.lean.authorised.diff` | addition | 650 | `6827ab81f9dd45255abaf8f19b2aa673994652a0856b72910968bf22bc0f5ec1` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/D5b5b_all_constant_statements.txt` | addition | 106664 | `7b2330bb5b819ed8261ac7b4a63847f383030d8ce03e130fe701df3a0066f1e2` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/D5b5b_declaration_statements.txt` | addition | 88404 | `992ed954fac916552cde65f4b1bc43a4e08a645ca0568f16d493744643da6ff4` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/D5b5b_declarations.json` | addition | 32554 | `337145e2ed3d64577cf9e430714447509643264ba2f0c7456d69d6d0c380360c` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/D5b5b_generated_constants.json` | addition | 4228 | `2cf72d69d11646ed97bd148572a19b6c975538751689f56dba35aa31a736ae9d` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/D5b5b_kernel_audit.txt` | addition | 26671 | `cf1b266e0ca957a770a2f4fb047b73c26d94c10d7664a36e0b2710d3f540eae7` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/D5b5b_theorem_statements.txt` | addition | 76567 | `ba8ce48b9bb6a098848cd8d85f9313408d58b17ca6b7e9a62b5bcbc523e98c81` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/Phase3AllConstantChecks.txt` | addition | 670633 | `924d5984f59edada7d09a6ebcc21d92bbe8d5d00da65031c2a80da65fabd7a1b` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/Phase3StatementChecks.txt` | addition | 529865 | `5dbd680deaa609c3aa23fb6b63a8c59543cdb39a244a2ef73482d73bb9acc2f6` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/PreservedArchiveStatementChecks.txt` | addition | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/PreservedPhase2AllConstantChecks.txt` | addition | 208152 | `3673e9712dce28fc6ad586678507055e3feb2da682913ae6cd7a0472a5504da7` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/PreservedPhase2StatementChecks.txt` | addition | 181685 | `d333e17ee4b86a785ec5a2a2a4e4673a8096b9df2cc3f735b0b079179670d029` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/ArchiveStatementChecks.lean` | addition | 39603 | `79ce3d27b3855ab980babd71c5373cc62fe16327ca8f4c10e6f08f741035f2d5` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/ArchiveStatementChecks.txt` | addition | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/Phase2AllConstantChecks.lean` | addition | 30533 | `359b609335b73315d8ebde8a7e78baa150c6c7f931f3462f16089fb14723ed4c` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/Phase2AllConstantChecks.txt` | addition | 208152 | `3673e9712dce28fc6ad586678507055e3feb2da682913ae6cd7a0472a5504da7` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/Phase2StatementChecks.lean` | addition | 25292 | `f795f515a62ab38aacf493c105b7428572d8bfb16383f04823174d036fc186cb` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/Phase2StatementChecks.txt` | addition | 181685 | `d333e17ee4b86a785ec5a2a2a4e4673a8096b9df2cc3f735b0b079179670d029` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/aggregate_build.txt` | addition | 40 | `4681a08273185295e24199796e9ac24ff6b51ad79e6303cff0ccd142e5477488` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/archived_build.txt` | addition | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/archived_kernel_audit.txt` | addition | 134964 | `efd742fc8d5eb637230020b10c97e7aaf91aa778d683381bd99aeb418eba68d5` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/archived_milestone_preservation.txt` | addition | 80 | `247e6b0f93a9055ce9a21ee772f7ec2b783013ef105bfc2b9fb029be1ce3d610` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/archived_statement_checks.txt` | addition | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/combined_kernel_audit.txt` | addition | 191333 | `b10c561352ad35436b80a21f251c073c5eef2538344e369d4cd253ade9f390ef` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_AffectedPartition.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_AlternatingGraph.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_Basic.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_BoundingBox.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_BoundingBoxCounterexamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_BoundingBoxExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_BoundingBoxReconstruction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_ComponentCardinality.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_Examples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_ExchangedArcGeometry.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_ExchangedCells.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_FiniteCardinality.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_FiniteCycles.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_GeometricExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_GeometricSkeleton.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_GeometricSupport.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_JoinSplitExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_JoinSplitIdentity.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_Lattice.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_LocalSurgery.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_Matching.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_OrbitCorrespondence.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_Phase2_All.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_Phase2_CurrentPermutation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_Phase2_EntryPorts.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBox.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBoxExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_Phase2_IntervalGeometry.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_Phase2_IntervalSupportReconstruction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitch.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitchExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstruction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstructionExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_Phase2_SegmentPermutation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_Phase2_SwitchCompatibility.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_Phase2_SwitchFactorisation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_ReconstructionBijection.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_ReconstructionConnectivity.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_ReconstructionExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_SegmentExtraction.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_SegmentGeometry.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_SequentialRepairing.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_SurgeryComputation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_TilingConnectivity.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_TruchetOrientation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_TruchetTiles.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_UnaffectedComponents.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/lake_version.txt` | addition | 53 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/lean_version.txt` | addition | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/verification_summary.json` | addition | 32197 | `51f1bdcc271568260a3d8c22beb7f25852a521e90a7bbd937d0fad076f927f52` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly_verification.txt` | addition | 2259 | `f92918f6f5fbb7454ce27a22ffdeb4c648738c4e7da0b17c06ca53ad5dad1409` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/authorised_update_results.json` | addition | 440 | `590c5b7f3403c07c5dd4418d85aff2bbba3b184bd7ebd255a6fc2e78b64582d4` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/combined_kernel_audit.txt` | addition | 354608 | `919622eed3b1097854739cc236fc2d11ce97efa1e9fe1054e6c9842183906cb2` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/compile_All.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/compile_CompanionHypergraph.txt` | addition | 698 | `90f773cc39e3500d66e8c9bfa73f7c4d7975fd65d54c6ff53f584bef5565b9cf` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/compile_CompanionIncidence.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/compile_GammaFlankingBounds.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/compile_GammaFlankingExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/compile_GammaGrowthBinExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/compile_GammaGrowthBins.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/compile_GammaPhysicalExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/compile_GammaPieces.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/compile_GammaReturn.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/compile_GammaReturnBoundingBox.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/compile_GammaReturnBoxExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/compile_GammaReturnExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/compile_GammaReturnFactorisation.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/compile_GammaReturnFactorisationExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/compile_GammaReturnOrbitExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/compile_GammaReturnOrbits.txt` | addition | 460 | `ed650cac294fbef4772910762c70c411fc015fd8dde994a0147af600f04a2f76` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/compile_GammaReturnSupport.txt` | addition | 117 | `175511cbf3b5ddc10a40f9328e0f82747168fea4968d9e14b13d21b04cc90abb` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/compile_GammaReturnSupportExamples.txt` | addition | 492 | `d7cd68bd8d47744489ff42c5d53b6422ab9b86e04dec1d992b17b18987a921db` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/compile_GammaSlotExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/compile_GammaSlots.txt` | addition | 862 | `e17f3296b317cde1972b99ab354305199b06a02b70c1ccd83a24d5f6c48d8b46` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/compile_GammaStar.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/compile_GammaStarExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/compile_InteractionBlocks.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/compile_InteractionBlocksExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/compile_LocalIncidence.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/compile_LocalIncidenceExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/compile_RoutingHypergraph.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/compile_RoutingHypergraphExamples.txt` | addition | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/lake_build.txt` | addition | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/lake_version.txt` | addition | 53 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/lean_version.txt` | addition | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/output_hashes.json` | addition | 18332 | `6f7b440e132dc1b0aef7da26f688700a024b4036591d1f4c39484555db2c46a9` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/phase3_build.txt` | addition | 3012 | `256487a578ed9d8e154acfe9d97f718ba5f2352de0c6475579a669cf09c33681` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/phase3_declarations.json` | addition | 198784 | `d1355aa004c11886d866ab99ff67ea0a3632a0db360428d0b6fee8e403fbb4ad` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/phase3_kernel_audit.txt` | addition | 163275 | `0633f482dc5620c37b4c1e6a0ff71f2aff46ef3c4eac2f4eb6230444d9f21dd6` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/physical_example_results.json` | addition | 92530 | `344101de01a04e5e8514d1ea87f57104952bc40b0aa6b88691cd8c2c8612a5b9` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/probes/Phase3AllConstantChecks.lean` | addition | 91419 | `5e6c1adf2a5587c19402014f740b238dcc2fb73073b4a171fa937b72d93f1bc3` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/probes/Phase3StatementChecks.lean` | addition | 68323 | `fcfb9d4bc8808c6f4c1d10b1c19f51bb300ec3bbdf4bc3b32bf92f277c8addc0` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/probes/PreservedArchiveStatementChecks.lean` | addition | 39560 | `c155dab2b11aeb6e7c851bec5956a23c40f05d8588e42e27763e634decb5f770` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/probes/PreservedPhase2AllConstantChecks.lean` | addition | 30490 | `35b9313a1601da691c543699462927dfae8ceb78707053762ccb11a0d2fceecc` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/probes/PreservedPhase2StatementChecks.lean` | addition | 25249 | `041fdd1e0c68c9c6d5158d1b59ed9a4d2f488d65945988fa424d131e8e84b195` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/TurmiteLean/Phase3/All.lean` | addition | 1290 | `dd9c11dcefadbba721e75f52fa6f46601f60579b7906f39ffd432b8c2c5b084b` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/TurmiteLean/Phase3/CompanionHypergraph.lean` | addition | 55593 | `f42ef812bcdcec9879cfb192fb681a6e630de83447b6b0afc80c093dbbcad60d` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/TurmiteLean/Phase3/CompanionIncidence.lean` | addition | 14828 | `4cf0dad3a8c892532db928f13da9bd0d4744b6e60c688d9b69ea9f6748643e7c` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/TurmiteLean/Phase3/GammaFlankingBounds.lean` | addition | 4291 | `fe6755dcd435bf010ba7481918fef05fadbf7d144f2fda05f4e3cca5b40277a9` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/TurmiteLean/Phase3/GammaFlankingExamples.lean` | addition | 5802 | `52dabf89ce3d5e311918de087913de292a0d448c9a27a753805fa7335a5b3990` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/TurmiteLean/Phase3/GammaGrowthBinExamples.lean` | addition | 13000 | `4be58b607f7aa2d8d1c51ae02f148dfff3e4f4d667747fba12a14540ea0c1d51` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/TurmiteLean/Phase3/GammaGrowthBins.lean` | addition | 9842 | `6540001b5e0aebca96e2ef67f551fe8789e35563729eff7939c479ccd1f702e4` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/TurmiteLean/Phase3/GammaPhysicalExamples.lean` | addition | 34336 | `4ee1f6b165be2c38d2ea0e42f6c525601734ee2e5bf62aaa8f6baa998d4f6844` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/TurmiteLean/Phase3/GammaPieces.lean` | addition | 23972 | `8c45ffbcf577ed54aaaf4d6b6d44af53e02b309a74252efe62ed64cca6999f45` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/TurmiteLean/Phase3/GammaReturn.lean` | addition | 13096 | `f3df349da9879c28f5daf2fdd77319633137f1bb3800e56383f736779cf28943` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/TurmiteLean/Phase3/GammaReturnBoundingBox.lean` | addition | 9970 | `a6068e4105768e93c89db4dad0b10b89af011251579279852e9b4b2632abc158` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/TurmiteLean/Phase3/GammaReturnBoxExamples.lean` | addition | 6591 | `3de2a010c1651474a8e86bd99fd047365d0eeded102af660f390f990548e18a2` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/TurmiteLean/Phase3/GammaReturnExamples.lean` | addition | 15701 | `1e7f02e00fea9c05a265e765046b1d3a7a82b7f80fa277b5534cabbfd121b7e0` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/TurmiteLean/Phase3/GammaReturnFactorisation.lean` | addition | 4513 | `0d7181ec3f9f14c1186abecbe5b391300f2ff53bffb82a52c836c074e74f8974` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean` | addition | 15251 | `fa7d7ed9ea4e4db984a98b97c0d852e463ea94319fc4788a43e07b174fdfa59a` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/TurmiteLean/Phase3/GammaReturnOrbitExamples.lean` | addition | 8016 | `bd8c3eae70cb59c567ba31646404db68f9ec383c56bfb3f7b39c6a0a4e1e12af` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/TurmiteLean/Phase3/GammaReturnOrbits.lean` | addition | 13606 | `4cafb21a0575fccd04b67e521e8a0bde35c10df3aad62a11d1d60a786c91885a` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/TurmiteLean/Phase3/GammaReturnSupport.lean` | addition | 17307 | `74407554fe88e1afa650c13043ca3bcd18c4a2fab0afbe8cd00b95a5a0d4ad75` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/TurmiteLean/Phase3/GammaReturnSupportExamples.lean` | addition | 6703 | `084d799ce771f7b831fdd338bdcbd5220d45eabbe7c101af84bddf79b4a26013` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/TurmiteLean/Phase3/GammaSlotExamples.lean` | addition | 7360 | `eb964589fc0002558770db1783f946e784f7f2d0bb8c07e32cfe70c78e722146` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/TurmiteLean/Phase3/GammaSlots.lean` | addition | 22006 | `cc8bb63f033f53cd3f5b70788e4f4cb58f3e4ce0dde68954b29a5531be1191ef` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/TurmiteLean/Phase3/GammaStar.lean` | addition | 9092 | `ac3e92c7b92583b0d016f3c6f48198047df4ecd9fb862ff2b6f156f2c3fdb17a` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/TurmiteLean/Phase3/GammaStarExamples.lean` | addition | 31721 | `9f38cd7158f0ef1651cb92c4c53395cc3963dedd24cc9f971c438d1acbf846b9` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/TurmiteLean/Phase3/InteractionBlocks.lean` | addition | 26187 | `18c3941d2f899c71b47721b7f92eca46354ff2f59528ee255fde489b20cf9a9b` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/TurmiteLean/Phase3/InteractionBlocksExamples.lean` | addition | 27683 | `4411178c5fa15b9499728f041c7c7a50a3be41a67790b4a7ba5f8d05913eac12` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/TurmiteLean/Phase3/LocalIncidence.lean` | addition | 12950 | `4e00fe3e262cd0db1d9118c680970a6a2952ae4d94881fbd30ebd1cf860e7037` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/TurmiteLean/Phase3/LocalIncidenceExamples.lean` | addition | 11128 | `775b691b7f75d4e43fb4c8f4980d68124389605356c38f8f03be93a18bcb437b` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/TurmiteLean/Phase3/RoutingHypergraph.lean` | addition | 14232 | `92d26e04efe7b2e53a59a51b23cfa895385946dbfd0771ee90633e4b2bf1c305` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/TurmiteLean/Phase3/RoutingHypergraphExamples.lean` | addition | 10351 | `b7e88f4fc0e3c4b6d37c6c9b7a922e8a7e77f45357b28aa2f79fa6c1050232ee` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/scripts/phase3/verify_D5b5.py` | addition | 15739 | `ef9d37545ccd7f7f8f4cc7069fbaf81ed2be3f11b7adfb326fc153127456efd4` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/scripts/verify_phase3.sh` | addition | 220 | `2ebbdb7260693aa9c1d4777c13d1b0c262d7517dc228ca99fc3ddbaa9e3c4a56` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/verification_summary.json` | addition | 19785 | `457cda89effca4b160a54b67b5dfa5fc70879f91b0afa5f6ef8a0264bbafd991` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/verify_phase3.sh.authorised.diff` | addition | 469 | `b55714e60df0d0b8f8cb4540f9b252af80632bc00dc633c0215948ccb2072dd2` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/gates/S4_retry1/whitespace_checks.json` | addition | 1613 | `4b479fec2cca30f6e827d2e48b679ffb5a964d8ada7f438a4fd06f9153f7b356` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/preservation_manifest.json` | addition | 867747 | `7d23c62ef9151054252b4079d957fd21e1f866a14dfc52055923f4c4ae3d6f14` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_evidence/theorem_specification_crosswalk.json` | addition | 128060 | `7a3f286480e67db4395046fa852d5506405c8bcbf36309531297888c14af9cc9` | accepted Phase III payload / historical evidence |
| `docs/phase3_D5b5b_report.md` | addition | 51026 | `dedf0845299408dce732ddbc4c3a45ae33f5d138b0a3336c0e5800d70fe9f152` | accepted Phase III payload / historical evidence |
| `docs/phase3_archive_preparation_report.md` | addition | 11871 | `985a3f9d0d1b14c3c5f247df605140814134c480b421d35c67839b1fce14d22b` | new closure documentation |
| `docs/phase3_archive_staging_manifest.md` | addition | external | `EXTERNAL` | new closure documentation |
| `docs/phase3_closure_report.md` | addition | 10927 | `9c67250115702af1b47385402ce147164afe18bb5cea0d3ce825a93ba8648d4b` | new closure documentation |
| `docs/phase3_closure_verification_log.md` | addition | 58126 | `96dac3c911c9c76d910df1aa6dc092ebe9456329b6d0bad43871d145acc0f4ed` | new closure documentation |
| `docs/phase3_formal_theorem_catalogue.md` | addition | 45406 | `00d0e1278c86c37e0e31c42ed8b503c8bc93b929ffd6ec06558ca6d9ff4e4707` | new closure documentation |
| `docs/phase3_manuscript_lean_correspondence.md` | addition | 916938 | `a52c4e8d0baf7ad6ba6edf69ebba2735ba4318021c411b1cd75b0f86c1aa5aab` | new closure documentation |
| `docs/phase3_reconciliation_issues.md` | addition | 13884 | `dd6e7ccfb22732ab6b76370b5b7d2effbf65757b5ca44fd30a503518f3142bb8` | new closure documentation |
| `docs/reconciliation_issues.md` | tracked unchanged | 17083 | `b8085661a2f1623cb544ca8c9077b4711207446553567c700b9e903a474258af` | v2 archived blob |
| `docs/release_integrity_note.md` | tracked unchanged | 9925 | `8427fa485bf628a32b8217a7daa7cef6adde753a4c90b6f216a3697eb18ab540` | v2 archived blob |
| `docs/theorem_statements.txt` | tracked unchanged | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` | v2 archived blob |
| `docs/verification_log.txt` | tracked unchanged | 1999 | `f342f6fe94f07fccecd11d8b559580f72a14091918f404fd3daeff590f6681df` | v2 archived blob |
| `lake-manifest.json` | tracked unchanged | 143 | `14b99eebecae7d07e05a9878e052c4a684502eb9d038f52919698a3f16ffa0ad` | v2 archived blob |
| `lakefile.toml` | tracked unchanged | 107 | `88295d5b784eb5fb33ec00890277b486c4d8e720929c0cc2ff3e33bfc6724314` | v2 archived blob |
| `lean-toolchain` | tracked unchanged | 25 | `d5edba4e4b8faad9c1baeadb265716d20d03be4d1a2647dc5e35b0c0325bea7b` | v2 archived blob |
| `scripts/KernelAudit.lean` | tracked unchanged | 714 | `22db59888375a67c7980147738c87f1750f25372212b0b2aeafa6a266bff3438` | v2 archived blob |
| `scripts/TheoremStatements.lean` | tracked unchanged | 39600 | `558fcb037150ee35a9bebfb34c642dad3526894858684d2e83168a508d1c5656` | v2 archived blob |
| `scripts/generate_statement_checks.py` | tracked unchanged | 1335 | `3efb70c9ec6c3a45cbe0a83c9f860524e5a1c519e0887edf109328e624fd43de` | v2 archived blob |
| `scripts/phase2/KernelAudit.lean` | tracked unchanged | 659 | `bac673fa4e264192be897de7cc8a5071cc8988a430cc10dcf683eb5b69d2355f` | v2 archived blob |
| `scripts/phase3/KernelAudit.lean` | addition | 806 | `96a99af8be529c7423dc617965f4b7c162d520daa79d3983f091dc95e7a49807` | accepted Phase III payload / historical evidence |
| `scripts/phase3/verify_D5b1.py` | addition | 13600 | `88b9fe925e092bb1945838b53c9544dd5b0d90927a1a934668309465e635e142` | accepted Phase III payload / historical evidence |
| `scripts/phase3/verify_D5b2.py` | addition | 14539 | `ff27a1bbee6e421acc3c94ac7c21425babe7091e1f971a31ebf040d4656bae62` | accepted Phase III payload / historical evidence |
| `scripts/phase3/verify_D5b3.py` | addition | 16179 | `011258ce6ca0b1136e11699c7ec84ed9f3133d707abc872f93246a7826221b46` | accepted Phase III payload / historical evidence |
| `scripts/phase3/verify_D5b4.py` | addition | 15247 | `c858ef96913e966258287034b45c109f3ef9acca95636d5325fc3e5d84a083be` | accepted Phase III payload / historical evidence |
| `scripts/phase3/verify_D5b4c.py` | addition | 15950 | `17f0fb741e51a8b774d1ebe316c0bafefc6f2f07b27053ff06ecd3f444ea56f9` | accepted Phase III payload / historical evidence |
| `scripts/phase3/verify_D5b5.py` | addition | 15739 | `ef9d37545ccd7f7f8f4cc7069fbaf81ed2be3f11b7adfb326fc153127456efd4` | accepted Phase III payload / historical evidence |
| `scripts/verify.sh` | tracked unchanged | 2252 | `7a8be5977d7f14b0735907a47abf3dfcf054e93134e7ddcb4ffad0dd73655e88` | v2 archived blob |
| `scripts/verify_phase2.py` | tracked unchanged | 21796 | `dc703d10b7efc02401150093f013a66d36fc404579727537caa7874189d680f3` | v2 archived blob |
| `scripts/verify_phase2.sh` | tracked unchanged | 205 | `9756e3f92c849ccc5027d0f353695453f9f400f5360e91109d09f273b36d197f` | v2 archived blob |
| `scripts/verify_phase2_D4b.py` | tracked unchanged | 9549 | `4a8ef939fd74626d920e8f2e0e669d1ca7c74a370376fc5682916740a06dea39` | v2 archived blob |
| `scripts/verify_phase3.sh` | addition | 220 | `2ebbdb7260693aa9c1d4777c13d1b0c262d7517dc228ca99fc3ddbaa9e3c4a56` | accepted Phase III payload / historical evidence |
| `scripts/verify_preserved_milestones.py` | tracked unchanged | 1312 | `214eb030caa7ef925f1c4a8a5479798de2f54578e11d39c0155bc7b8e53dc40b` | v2 archived blob |

## Proposed explicit staging commands — DO NOT EXECUTE WITHOUT APPROVAL

These commands are printed for review only. Each selects one explicitly allowlisted file. There are exactly 2,540 commands, one per addition; the 871 inherited tracked files need no staging. Do not replace this list with a directory, wildcard, `git add -A` or a general untracked-file selection.

```sh
cd /Users/liamwelsh/Claude/turmite-lean
git add -- TurmiteLean/Phase3/All.lean
git add -- TurmiteLean/Phase3/CompanionHypergraph.lean
git add -- TurmiteLean/Phase3/CompanionIncidence.lean
git add -- TurmiteLean/Phase3/GammaFlankingBounds.lean
git add -- TurmiteLean/Phase3/GammaFlankingExamples.lean
git add -- TurmiteLean/Phase3/GammaGrowthBinExamples.lean
git add -- TurmiteLean/Phase3/GammaGrowthBins.lean
git add -- TurmiteLean/Phase3/GammaPhysicalExamples.lean
git add -- TurmiteLean/Phase3/GammaPieces.lean
git add -- TurmiteLean/Phase3/GammaReturn.lean
git add -- TurmiteLean/Phase3/GammaReturnBoundingBox.lean
git add -- TurmiteLean/Phase3/GammaReturnBoxExamples.lean
git add -- TurmiteLean/Phase3/GammaReturnExamples.lean
git add -- TurmiteLean/Phase3/GammaReturnFactorisation.lean
git add -- TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean
git add -- TurmiteLean/Phase3/GammaReturnOrbitExamples.lean
git add -- TurmiteLean/Phase3/GammaReturnOrbits.lean
git add -- TurmiteLean/Phase3/GammaReturnSupport.lean
git add -- TurmiteLean/Phase3/GammaReturnSupportExamples.lean
git add -- TurmiteLean/Phase3/GammaSlotExamples.lean
git add -- TurmiteLean/Phase3/GammaSlots.lean
git add -- TurmiteLean/Phase3/GammaStar.lean
git add -- TurmiteLean/Phase3/GammaStarExamples.lean
git add -- TurmiteLean/Phase3/InteractionBlocks.lean
git add -- TurmiteLean/Phase3/InteractionBlocksExamples.lean
git add -- TurmiteLean/Phase3/LocalIncidence.lean
git add -- TurmiteLean/Phase3/LocalIncidenceExamples.lean
git add -- TurmiteLean/Phase3/RoutingHypergraph.lean
git add -- TurmiteLean/Phase3/RoutingHypergraphExamples.lean
git add -- docs/phase3_D5a_implementation_plan.md
git add -- docs/phase3_D5a_mathematical_specification.md
git add -- docs/phase3_D5b1_evidence/completion_checks.json
git add -- docs/phase3_D5b1_evidence/final/Phase3AllConstantChecks.lean
git add -- docs/phase3_D5b1_evidence/final/Phase3AllConstantChecks.txt
git add -- docs/phase3_D5b1_evidence/final/Phase3StatementChecks.lean
git add -- docs/phase3_D5b1_evidence/final/Phase3StatementChecks.txt
git add -- docs/phase3_D5b1_evidence/final/PreservedArchiveStatementChecks.lean
git add -- docs/phase3_D5b1_evidence/final/PreservedArchiveStatementChecks.txt
git add -- docs/phase3_D5b1_evidence/final/PreservedPhase2AllConstantChecks.lean
git add -- docs/phase3_D5b1_evidence/final/PreservedPhase2AllConstantChecks.txt
git add -- docs/phase3_D5b1_evidence/final/PreservedPhase2StatementChecks.lean
git add -- docs/phase3_D5b1_evidence/final/PreservedPhase2StatementChecks.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/ArchiveStatementChecks.lean
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/ArchiveStatementChecks.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/Phase2AllConstantChecks.lean
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/Phase2AllConstantChecks.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/Phase2StatementChecks.lean
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/Phase2StatementChecks.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/aggregate_build.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/archived_build.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/archived_kernel_audit.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/archived_milestone_preservation.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/archived_statement_checks.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/combined_kernel_audit.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_AffectedPartition.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_AlternatingGraph.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_Basic.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_BoundingBox.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_BoundingBoxCounterexamples.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_BoundingBoxExamples.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_BoundingBoxReconstruction.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_ComponentCardinality.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_Examples.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_ExchangedArcGeometry.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_ExchangedCells.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_FiniteCardinality.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_FiniteCycles.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_GeometricExamples.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_GeometricSkeleton.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_GeometricSupport.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_JoinSplitExamples.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_JoinSplitIdentity.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_Lattice.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_LocalSurgery.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_Matching.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_OrbitCorrespondence.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_All.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_CurrentPermutation.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_EntryPorts.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBox.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBoxExamples.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_IntervalGeometry.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_IntervalSupportReconstruction.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitch.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitchExamples.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstruction.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstructionExamples.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_SegmentPermutation.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_SwitchCompatibility.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_SwitchFactorisation.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_ReconstructionBijection.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_ReconstructionConnectivity.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_ReconstructionExamples.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_SegmentExtraction.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_SegmentGeometry.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_SequentialRepairing.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_SurgeryComputation.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_TilingConnectivity.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_TruchetOrientation.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_TruchetTiles.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/compile_TurmiteLean_UnaffectedComponents.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/lake_version.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/lean_version.txt
git add -- docs/phase3_D5b1_evidence/final/archive_readonly/verification_summary.json
git add -- docs/phase3_D5b1_evidence/final/archive_readonly_verification.txt
git add -- docs/phase3_D5b1_evidence/final/combined_kernel_audit.txt
git add -- docs/phase3_D5b1_evidence/final/compile_All.txt
git add -- docs/phase3_D5b1_evidence/final/compile_LocalIncidence.txt
git add -- docs/phase3_D5b1_evidence/final/compile_LocalIncidenceExamples.txt
git add -- docs/phase3_D5b1_evidence/final/lake_build.txt
git add -- docs/phase3_D5b1_evidence/final/lake_version.txt
git add -- docs/phase3_D5b1_evidence/final/lean_version.txt
git add -- docs/phase3_D5b1_evidence/final/output_hashes.json
git add -- docs/phase3_D5b1_evidence/final/phase3_build.txt
git add -- docs/phase3_D5b1_evidence/final/phase3_declarations.json
git add -- docs/phase3_D5b1_evidence/final/phase3_generated_constants.json
git add -- docs/phase3_D5b1_evidence/final/phase3_kernel_audit.txt
git add -- docs/phase3_D5b1_evidence/final/phase3_theorem_statements.txt
git add -- docs/phase3_D5b1_evidence/final/physical_example_results.json
git add -- docs/phase3_D5b1_evidence/final/preservation_results.json
git add -- docs/phase3_D5b1_evidence/final/verification_summary.json
git add -- docs/phase3_D5b1_evidence/preservation_manifest.json
git add -- docs/phase3_D5b1_report.md
git add -- docs/phase3_D5b2_evidence/completion_checks.json
git add -- docs/phase3_D5b2_evidence/final/D5b2_all_constant_statements.txt
git add -- docs/phase3_D5b2_evidence/final/D5b2_declaration_statements.txt
git add -- docs/phase3_D5b2_evidence/final/D5b2_declarations.json
git add -- docs/phase3_D5b2_evidence/final/D5b2_generated_constants.json
git add -- docs/phase3_D5b2_evidence/final/D5b2_kernel_audit.txt
git add -- docs/phase3_D5b2_evidence/final/D5b2_theorem_statements.txt
git add -- docs/phase3_D5b2_evidence/final/Phase3AllConstantChecks.lean
git add -- docs/phase3_D5b2_evidence/final/Phase3AllConstantChecks.txt
git add -- docs/phase3_D5b2_evidence/final/Phase3StatementChecks.lean
git add -- docs/phase3_D5b2_evidence/final/Phase3StatementChecks.txt
git add -- docs/phase3_D5b2_evidence/final/PreservedArchiveStatementChecks.lean
git add -- docs/phase3_D5b2_evidence/final/PreservedArchiveStatementChecks.txt
git add -- docs/phase3_D5b2_evidence/final/PreservedPhase2AllConstantChecks.lean
git add -- docs/phase3_D5b2_evidence/final/PreservedPhase2AllConstantChecks.txt
git add -- docs/phase3_D5b2_evidence/final/PreservedPhase2StatementChecks.lean
git add -- docs/phase3_D5b2_evidence/final/PreservedPhase2StatementChecks.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/ArchiveStatementChecks.lean
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/ArchiveStatementChecks.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/Phase2AllConstantChecks.lean
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/Phase2AllConstantChecks.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/Phase2StatementChecks.lean
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/Phase2StatementChecks.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/aggregate_build.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/archived_build.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/archived_kernel_audit.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/archived_milestone_preservation.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/archived_statement_checks.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/combined_kernel_audit.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_AffectedPartition.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_AlternatingGraph.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_Basic.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_BoundingBox.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_BoundingBoxCounterexamples.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_BoundingBoxExamples.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_BoundingBoxReconstruction.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_ComponentCardinality.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_Examples.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_ExchangedArcGeometry.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_ExchangedCells.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_FiniteCardinality.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_FiniteCycles.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_GeometricExamples.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_GeometricSkeleton.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_GeometricSupport.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_JoinSplitExamples.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_JoinSplitIdentity.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_Lattice.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_LocalSurgery.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_Matching.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_OrbitCorrespondence.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_All.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_CurrentPermutation.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_EntryPorts.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBox.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBoxExamples.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_IntervalGeometry.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_IntervalSupportReconstruction.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitch.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitchExamples.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstruction.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstructionExamples.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_SegmentPermutation.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_SwitchCompatibility.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_SwitchFactorisation.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_ReconstructionBijection.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_ReconstructionConnectivity.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_ReconstructionExamples.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_SegmentExtraction.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_SegmentGeometry.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_SequentialRepairing.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_SurgeryComputation.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_TilingConnectivity.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_TruchetOrientation.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_TruchetTiles.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/compile_TurmiteLean_UnaffectedComponents.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/lake_version.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/lean_version.txt
git add -- docs/phase3_D5b2_evidence/final/archive_readonly/verification_summary.json
git add -- docs/phase3_D5b2_evidence/final/archive_readonly_verification.txt
git add -- docs/phase3_D5b2_evidence/final/combined_kernel_audit.txt
git add -- docs/phase3_D5b2_evidence/final/compile_All.txt
git add -- docs/phase3_D5b2_evidence/final/compile_LocalIncidence.txt
git add -- docs/phase3_D5b2_evidence/final/compile_LocalIncidenceExamples.txt
git add -- docs/phase3_D5b2_evidence/final/compile_RoutingHypergraph.txt
git add -- docs/phase3_D5b2_evidence/final/compile_RoutingHypergraphExamples.txt
git add -- docs/phase3_D5b2_evidence/final/lake_build.txt
git add -- docs/phase3_D5b2_evidence/final/lake_version.txt
git add -- docs/phase3_D5b2_evidence/final/lean_version.txt
git add -- docs/phase3_D5b2_evidence/final/output_hashes.json
git add -- docs/phase3_D5b2_evidence/final/phase3_build.txt
git add -- docs/phase3_D5b2_evidence/final/phase3_declarations.json
git add -- docs/phase3_D5b2_evidence/final/phase3_generated_constants.json
git add -- docs/phase3_D5b2_evidence/final/phase3_kernel_audit.txt
git add -- docs/phase3_D5b2_evidence/final/physical_example_results.json
git add -- docs/phase3_D5b2_evidence/final/preservation_results.json
git add -- docs/phase3_D5b2_evidence/final/verification_summary.json
git add -- docs/phase3_D5b2_evidence/final/whitespace_checks.json
git add -- docs/phase3_D5b2_evidence/preservation_manifest.json
git add -- docs/phase3_D5b2_report.md
git add -- docs/phase3_D5b3_evidence/C1_certificate.json
git add -- docs/phase3_D5b3_evidence/checkpoints/checkpoint1/AllChecks.lean
git add -- docs/phase3_D5b3_evidence/checkpoints/checkpoint1/NamedChecks.lean
git add -- docs/phase3_D5b3_evidence/checkpoints/checkpoint1/aggregate_build.txt
git add -- docs/phase3_D5b3_evidence/checkpoints/checkpoint1/all_types.txt
git add -- docs/phase3_D5b3_evidence/checkpoints/checkpoint1/declarations.json
git add -- docs/phase3_D5b3_evidence/checkpoints/checkpoint1/kernel.txt
git add -- docs/phase3_D5b3_evidence/checkpoints/checkpoint1/lake_build.txt
git add -- docs/phase3_D5b3_evidence/checkpoints/checkpoint1/named_types.txt
git add -- docs/phase3_D5b3_evidence/checkpoints/checkpoint1/summary.json
git add -- docs/phase3_D5b3_evidence/checkpoints/checkpoint2/AllChecks.lean
git add -- docs/phase3_D5b3_evidence/checkpoints/checkpoint2/NamedChecks.lean
git add -- docs/phase3_D5b3_evidence/checkpoints/checkpoint2/aggregate_build.txt
git add -- docs/phase3_D5b3_evidence/checkpoints/checkpoint2/all_types.txt
git add -- docs/phase3_D5b3_evidence/checkpoints/checkpoint2/declarations.json
git add -- docs/phase3_D5b3_evidence/checkpoints/checkpoint2/kernel.txt
git add -- docs/phase3_D5b3_evidence/checkpoints/checkpoint2/lake_build.txt
git add -- docs/phase3_D5b3_evidence/checkpoints/checkpoint2/named_types.txt
git add -- docs/phase3_D5b3_evidence/checkpoints/checkpoint2/summary.json
git add -- docs/phase3_D5b3_evidence/checkpoints/checkpoint3/AllChecks.lean
git add -- docs/phase3_D5b3_evidence/checkpoints/checkpoint3/NamedChecks.lean
git add -- docs/phase3_D5b3_evidence/checkpoints/checkpoint3/aggregate_build.txt
git add -- docs/phase3_D5b3_evidence/checkpoints/checkpoint3/all_types.txt
git add -- docs/phase3_D5b3_evidence/checkpoints/checkpoint3/declarations.json
git add -- docs/phase3_D5b3_evidence/checkpoints/checkpoint3/kernel.txt
git add -- docs/phase3_D5b3_evidence/checkpoints/checkpoint3/lake_build.txt
git add -- docs/phase3_D5b3_evidence/checkpoints/checkpoint3/named_types.txt
git add -- docs/phase3_D5b3_evidence/checkpoints/checkpoint3/summary.json
git add -- docs/phase3_D5b3_evidence/checkpoints/checkpoint4/AllChecks.lean
git add -- docs/phase3_D5b3_evidence/checkpoints/checkpoint4/NamedChecks.lean
git add -- docs/phase3_D5b3_evidence/checkpoints/checkpoint4/aggregate_build.txt
git add -- docs/phase3_D5b3_evidence/checkpoints/checkpoint4/all_types.txt
git add -- docs/phase3_D5b3_evidence/checkpoints/checkpoint4/declarations.json
git add -- docs/phase3_D5b3_evidence/checkpoints/checkpoint4/kernel.txt
git add -- docs/phase3_D5b3_evidence/checkpoints/checkpoint4/lake_build.txt
git add -- docs/phase3_D5b3_evidence/checkpoints/checkpoint4/named_types.txt
git add -- docs/phase3_D5b3_evidence/checkpoints/checkpoint4/summary.json
git add -- docs/phase3_D5b3_evidence/checkpoints/checkpoint4_final/AllChecks.lean
git add -- docs/phase3_D5b3_evidence/checkpoints/checkpoint4_final/NamedChecks.lean
git add -- docs/phase3_D5b3_evidence/checkpoints/checkpoint4_final/aggregate_build.txt
git add -- docs/phase3_D5b3_evidence/checkpoints/checkpoint4_final/all_types.txt
git add -- docs/phase3_D5b3_evidence/checkpoints/checkpoint4_final/declarations.json
git add -- docs/phase3_D5b3_evidence/checkpoints/checkpoint4_final/kernel.txt
git add -- docs/phase3_D5b3_evidence/checkpoints/checkpoint4_final/lake_build.txt
git add -- docs/phase3_D5b3_evidence/checkpoints/checkpoint4_final/named_types.txt
git add -- docs/phase3_D5b3_evidence/checkpoints/checkpoint4_final/summary.json
git add -- docs/phase3_D5b3_evidence/completion_checks.json
git add -- docs/phase3_D5b3_evidence/diagnostics/initial_namespace_audit/D5b3_declaration_statements.txt
git add -- docs/phase3_D5b3_evidence/diagnostics/initial_namespace_audit/D5b3_declarations.json
git add -- docs/phase3_D5b3_evidence/diagnostics/initial_namespace_audit/D5b3_theorem_statements.txt
git add -- docs/phase3_D5b3_evidence/diagnostics/initial_namespace_audit/Phase3StatementChecks.lean
git add -- docs/phase3_D5b3_evidence/diagnostics/initial_namespace_audit/Phase3StatementChecks.txt
git add -- docs/phase3_D5b3_evidence/diagnostics/initial_namespace_audit/combined_kernel_audit.txt
git add -- docs/phase3_D5b3_evidence/diagnostics/initial_namespace_audit/compile_All.txt
git add -- docs/phase3_D5b3_evidence/diagnostics/initial_namespace_audit/compile_InteractionBlocks.txt
git add -- docs/phase3_D5b3_evidence/diagnostics/initial_namespace_audit/compile_InteractionBlocksExamples.txt
git add -- docs/phase3_D5b3_evidence/diagnostics/initial_namespace_audit/compile_LocalIncidence.txt
git add -- docs/phase3_D5b3_evidence/diagnostics/initial_namespace_audit/compile_LocalIncidenceExamples.txt
git add -- docs/phase3_D5b3_evidence/diagnostics/initial_namespace_audit/compile_RoutingHypergraph.txt
git add -- docs/phase3_D5b3_evidence/diagnostics/initial_namespace_audit/compile_RoutingHypergraphExamples.txt
git add -- docs/phase3_D5b3_evidence/diagnostics/initial_namespace_audit/lake_build.txt
git add -- docs/phase3_D5b3_evidence/diagnostics/initial_namespace_audit/lake_version.txt
git add -- docs/phase3_D5b3_evidence/diagnostics/initial_namespace_audit/lean_version.txt
git add -- docs/phase3_D5b3_evidence/diagnostics/initial_namespace_audit/phase3_build.txt
git add -- docs/phase3_D5b3_evidence/diagnostics/initial_namespace_audit/phase3_declarations.json
git add -- docs/phase3_D5b3_evidence/diagnostics/initial_namespace_audit/verification_summary.json
git add -- docs/phase3_D5b3_evidence/final/D5b3_all_constant_statements.txt
git add -- docs/phase3_D5b3_evidence/final/D5b3_declaration_statements.txt
git add -- docs/phase3_D5b3_evidence/final/D5b3_declarations.json
git add -- docs/phase3_D5b3_evidence/final/D5b3_generated_constants.json
git add -- docs/phase3_D5b3_evidence/final/D5b3_kernel_audit.txt
git add -- docs/phase3_D5b3_evidence/final/D5b3_theorem_statements.txt
git add -- docs/phase3_D5b3_evidence/final/Phase3AllConstantChecks.lean
git add -- docs/phase3_D5b3_evidence/final/Phase3AllConstantChecks.txt
git add -- docs/phase3_D5b3_evidence/final/Phase3StatementChecks.lean
git add -- docs/phase3_D5b3_evidence/final/Phase3StatementChecks.txt
git add -- docs/phase3_D5b3_evidence/final/PreservedArchiveStatementChecks.lean
git add -- docs/phase3_D5b3_evidence/final/PreservedArchiveStatementChecks.txt
git add -- docs/phase3_D5b3_evidence/final/PreservedPhase2AllConstantChecks.lean
git add -- docs/phase3_D5b3_evidence/final/PreservedPhase2AllConstantChecks.txt
git add -- docs/phase3_D5b3_evidence/final/PreservedPhase2StatementChecks.lean
git add -- docs/phase3_D5b3_evidence/final/PreservedPhase2StatementChecks.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/ArchiveStatementChecks.lean
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/ArchiveStatementChecks.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/Phase2AllConstantChecks.lean
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/Phase2AllConstantChecks.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/Phase2StatementChecks.lean
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/Phase2StatementChecks.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/aggregate_build.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/archived_build.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/archived_kernel_audit.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/archived_milestone_preservation.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/archived_statement_checks.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/combined_kernel_audit.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_AffectedPartition.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_AlternatingGraph.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_Basic.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_BoundingBox.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_BoundingBoxCounterexamples.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_BoundingBoxExamples.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_BoundingBoxReconstruction.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_ComponentCardinality.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_Examples.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_ExchangedArcGeometry.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_ExchangedCells.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_FiniteCardinality.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_FiniteCycles.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_GeometricExamples.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_GeometricSkeleton.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_GeometricSupport.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_JoinSplitExamples.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_JoinSplitIdentity.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_Lattice.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_LocalSurgery.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_Matching.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_OrbitCorrespondence.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_All.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_CurrentPermutation.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_EntryPorts.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBox.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBoxExamples.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_IntervalGeometry.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_IntervalSupportReconstruction.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitch.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitchExamples.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstruction.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstructionExamples.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_SegmentPermutation.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_SwitchCompatibility.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_SwitchFactorisation.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_ReconstructionBijection.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_ReconstructionConnectivity.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_ReconstructionExamples.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_SegmentExtraction.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_SegmentGeometry.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_SequentialRepairing.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_SurgeryComputation.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_TilingConnectivity.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_TruchetOrientation.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_TruchetTiles.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/compile_TurmiteLean_UnaffectedComponents.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/lake_version.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/lean_version.txt
git add -- docs/phase3_D5b3_evidence/final/archive_readonly/verification_summary.json
git add -- docs/phase3_D5b3_evidence/final/archive_readonly_verification.txt
git add -- docs/phase3_D5b3_evidence/final/combined_kernel_audit.txt
git add -- docs/phase3_D5b3_evidence/final/compile_All.txt
git add -- docs/phase3_D5b3_evidence/final/compile_InteractionBlocks.txt
git add -- docs/phase3_D5b3_evidence/final/compile_InteractionBlocksExamples.txt
git add -- docs/phase3_D5b3_evidence/final/compile_LocalIncidence.txt
git add -- docs/phase3_D5b3_evidence/final/compile_LocalIncidenceExamples.txt
git add -- docs/phase3_D5b3_evidence/final/compile_RoutingHypergraph.txt
git add -- docs/phase3_D5b3_evidence/final/compile_RoutingHypergraphExamples.txt
git add -- docs/phase3_D5b3_evidence/final/lake_build.txt
git add -- docs/phase3_D5b3_evidence/final/lake_version.txt
git add -- docs/phase3_D5b3_evidence/final/lean_version.txt
git add -- docs/phase3_D5b3_evidence/final/output_hashes.json
git add -- docs/phase3_D5b3_evidence/final/phase3_build.txt
git add -- docs/phase3_D5b3_evidence/final/phase3_declarations.json
git add -- docs/phase3_D5b3_evidence/final/phase3_generated_constants.json
git add -- docs/phase3_D5b3_evidence/final/phase3_kernel_audit.txt
git add -- docs/phase3_D5b3_evidence/final/physical_example_results.json
git add -- docs/phase3_D5b3_evidence/final/preservation_results.json
git add -- docs/phase3_D5b3_evidence/final/verification_summary.json
git add -- docs/phase3_D5b3_evidence/final/whitespace_checks.json
git add -- docs/phase3_D5b3_evidence/preservation_manifest.json
git add -- docs/phase3_D5b3_report.md
git add -- docs/phase3_D5b4a_gamma_star_specification.md
git add -- docs/phase3_D5b4a_implementation_plan.md
git add -- docs/phase3_D5b4b_evidence/checkpoints/G2_restriction_before_quotient.json
git add -- docs/phase3_D5b4b_evidence/checkpoints/G2_restriction_before_quotient.lean
git add -- docs/phase3_D5b4b_evidence/completion_checks.json
git add -- docs/phase3_D5b4b_evidence/final/D5b4b_all_constant_statements.txt
git add -- docs/phase3_D5b4b_evidence/final/D5b4b_declaration_statements.txt
git add -- docs/phase3_D5b4b_evidence/final/D5b4b_declarations.json
git add -- docs/phase3_D5b4b_evidence/final/D5b4b_generated_constants.json
git add -- docs/phase3_D5b4b_evidence/final/D5b4b_kernel_audit.txt
git add -- docs/phase3_D5b4b_evidence/final/D5b4b_theorem_statements.txt
git add -- docs/phase3_D5b4b_evidence/final/Phase3AllConstantChecks.txt
git add -- docs/phase3_D5b4b_evidence/final/Phase3StatementChecks.txt
git add -- docs/phase3_D5b4b_evidence/final/PreservedArchiveStatementChecks.txt
git add -- docs/phase3_D5b4b_evidence/final/PreservedPhase2AllConstantChecks.txt
git add -- docs/phase3_D5b4b_evidence/final/PreservedPhase2StatementChecks.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/ArchiveStatementChecks.lean
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/ArchiveStatementChecks.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/Phase2AllConstantChecks.lean
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/Phase2AllConstantChecks.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/Phase2StatementChecks.lean
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/Phase2StatementChecks.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/aggregate_build.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/archived_build.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/archived_kernel_audit.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/archived_milestone_preservation.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/archived_statement_checks.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/combined_kernel_audit.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_AffectedPartition.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_AlternatingGraph.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_Basic.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_BoundingBox.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_BoundingBoxCounterexamples.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_BoundingBoxExamples.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_BoundingBoxReconstruction.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_ComponentCardinality.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_Examples.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_ExchangedArcGeometry.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_ExchangedCells.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_FiniteCardinality.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_FiniteCycles.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_GeometricExamples.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_GeometricSkeleton.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_GeometricSupport.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_JoinSplitExamples.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_JoinSplitIdentity.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_Lattice.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_LocalSurgery.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_Matching.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_OrbitCorrespondence.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_All.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_CurrentPermutation.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_EntryPorts.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBox.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBoxExamples.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_IntervalGeometry.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_IntervalSupportReconstruction.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitch.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitchExamples.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstruction.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstructionExamples.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_SegmentPermutation.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_SwitchCompatibility.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_SwitchFactorisation.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_ReconstructionBijection.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_ReconstructionConnectivity.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_ReconstructionExamples.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_SegmentExtraction.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_SegmentGeometry.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_SequentialRepairing.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_SurgeryComputation.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_TilingConnectivity.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_TruchetOrientation.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_TruchetTiles.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/compile_TurmiteLean_UnaffectedComponents.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/lake_version.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/lean_version.txt
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly/verification_summary.json
git add -- docs/phase3_D5b4b_evidence/final/archive_readonly_verification.txt
git add -- docs/phase3_D5b4b_evidence/final/authorised_update_results.json
git add -- docs/phase3_D5b4b_evidence/final/combined_kernel_audit.txt
git add -- docs/phase3_D5b4b_evidence/final/compile_All.txt
git add -- docs/phase3_D5b4b_evidence/final/compile_CompanionHypergraph.txt
git add -- docs/phase3_D5b4b_evidence/final/compile_CompanionIncidence.txt
git add -- docs/phase3_D5b4b_evidence/final/compile_GammaPhysicalExamples.txt
git add -- docs/phase3_D5b4b_evidence/final/compile_GammaPieces.txt
git add -- docs/phase3_D5b4b_evidence/final/compile_GammaStar.txt
git add -- docs/phase3_D5b4b_evidence/final/compile_GammaStarExamples.txt
git add -- docs/phase3_D5b4b_evidence/final/compile_InteractionBlocks.txt
git add -- docs/phase3_D5b4b_evidence/final/compile_InteractionBlocksExamples.txt
git add -- docs/phase3_D5b4b_evidence/final/compile_LocalIncidence.txt
git add -- docs/phase3_D5b4b_evidence/final/compile_LocalIncidenceExamples.txt
git add -- docs/phase3_D5b4b_evidence/final/compile_RoutingHypergraph.txt
git add -- docs/phase3_D5b4b_evidence/final/compile_RoutingHypergraphExamples.txt
git add -- docs/phase3_D5b4b_evidence/final/lake_build.txt
git add -- docs/phase3_D5b4b_evidence/final/lake_version.txt
git add -- docs/phase3_D5b4b_evidence/final/lean_version.txt
git add -- docs/phase3_D5b4b_evidence/final/output_hashes.json
git add -- docs/phase3_D5b4b_evidence/final/phase3_build.txt
git add -- docs/phase3_D5b4b_evidence/final/phase3_declarations.json
git add -- docs/phase3_D5b4b_evidence/final/phase3_kernel_audit.txt
git add -- docs/phase3_D5b4b_evidence/final/physical_example_results.json
git add -- docs/phase3_D5b4b_evidence/final/probes/Phase3AllConstantChecks.lean
git add -- docs/phase3_D5b4b_evidence/final/probes/Phase3StatementChecks.lean
git add -- docs/phase3_D5b4b_evidence/final/probes/PreservedArchiveStatementChecks.lean
git add -- docs/phase3_D5b4b_evidence/final/probes/PreservedPhase2AllConstantChecks.lean
git add -- docs/phase3_D5b4b_evidence/final/probes/PreservedPhase2StatementChecks.lean
git add -- docs/phase3_D5b4b_evidence/final/verification_summary.json
git add -- docs/phase3_D5b4b_evidence/final/whitespace_checks.json
git add -- docs/phase3_D5b4b_evidence/gates/G1/D5b4b_all_constant_statements.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/D5b4b_declaration_statements.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/D5b4b_declarations.json
git add -- docs/phase3_D5b4b_evidence/gates/G1/D5b4b_generated_constants.json
git add -- docs/phase3_D5b4b_evidence/gates/G1/D5b4b_kernel_audit.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/D5b4b_theorem_statements.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/Phase3AllConstantChecks.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/Phase3StatementChecks.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/PreservedArchiveStatementChecks.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/PreservedPhase2AllConstantChecks.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/PreservedPhase2StatementChecks.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/ArchiveStatementChecks.lean
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/ArchiveStatementChecks.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/Phase2AllConstantChecks.lean
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/Phase2AllConstantChecks.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/Phase2StatementChecks.lean
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/Phase2StatementChecks.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/aggregate_build.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/archived_build.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/archived_kernel_audit.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/archived_milestone_preservation.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/archived_statement_checks.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/combined_kernel_audit.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_AffectedPartition.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_AlternatingGraph.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_Basic.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_BoundingBox.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_BoundingBoxCounterexamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_BoundingBoxExamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_BoundingBoxReconstruction.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_ComponentCardinality.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_Examples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_ExchangedArcGeometry.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_ExchangedCells.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_FiniteCardinality.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_FiniteCycles.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_GeometricExamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_GeometricSkeleton.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_GeometricSupport.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_JoinSplitExamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_JoinSplitIdentity.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_Lattice.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_LocalSurgery.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_Matching.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_OrbitCorrespondence.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_Phase2_All.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_Phase2_CurrentPermutation.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_Phase2_EntryPorts.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBox.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBoxExamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_Phase2_IntervalGeometry.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_Phase2_IntervalSupportReconstruction.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitch.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitchExamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstruction.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstructionExamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_Phase2_SegmentPermutation.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_Phase2_SwitchCompatibility.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_Phase2_SwitchFactorisation.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_ReconstructionBijection.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_ReconstructionConnectivity.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_ReconstructionExamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_SegmentExtraction.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_SegmentGeometry.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_SequentialRepairing.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_SurgeryComputation.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_TilingConnectivity.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_TruchetOrientation.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_TruchetTiles.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/compile_TurmiteLean_UnaffectedComponents.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/lake_version.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/lean_version.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly/verification_summary.json
git add -- docs/phase3_D5b4b_evidence/gates/G1/archive_readonly_verification.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/authorised_update_results.json
git add -- docs/phase3_D5b4b_evidence/gates/G1/combined_kernel_audit.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/compile_All.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/compile_GammaStar.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/compile_GammaStarExamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/compile_InteractionBlocks.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/compile_InteractionBlocksExamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/compile_LocalIncidence.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/compile_LocalIncidenceExamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/compile_RoutingHypergraph.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/compile_RoutingHypergraphExamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/lake_build.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/lake_version.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/lean_version.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/output_hashes.json
git add -- docs/phase3_D5b4b_evidence/gates/G1/phase3_build.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/phase3_declarations.json
git add -- docs/phase3_D5b4b_evidence/gates/G1/phase3_kernel_audit.txt
git add -- docs/phase3_D5b4b_evidence/gates/G1/physical_example_results.json
git add -- docs/phase3_D5b4b_evidence/gates/G1/probes/Phase3AllConstantChecks.lean
git add -- docs/phase3_D5b4b_evidence/gates/G1/probes/Phase3StatementChecks.lean
git add -- docs/phase3_D5b4b_evidence/gates/G1/probes/PreservedArchiveStatementChecks.lean
git add -- docs/phase3_D5b4b_evidence/gates/G1/probes/PreservedPhase2AllConstantChecks.lean
git add -- docs/phase3_D5b4b_evidence/gates/G1/probes/PreservedPhase2StatementChecks.lean
git add -- docs/phase3_D5b4b_evidence/gates/G1/verification_summary.json
git add -- docs/phase3_D5b4b_evidence/gates/G1/whitespace_checks.json
git add -- docs/phase3_D5b4b_evidence/gates/G2/D5b4b_all_constant_statements.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/D5b4b_declaration_statements.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/D5b4b_declarations.json
git add -- docs/phase3_D5b4b_evidence/gates/G2/D5b4b_generated_constants.json
git add -- docs/phase3_D5b4b_evidence/gates/G2/D5b4b_kernel_audit.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/D5b4b_theorem_statements.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/Phase3AllConstantChecks.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/Phase3StatementChecks.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/PreservedArchiveStatementChecks.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/PreservedPhase2AllConstantChecks.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/PreservedPhase2StatementChecks.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/ArchiveStatementChecks.lean
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/ArchiveStatementChecks.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/Phase2AllConstantChecks.lean
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/Phase2AllConstantChecks.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/Phase2StatementChecks.lean
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/Phase2StatementChecks.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/aggregate_build.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/archived_build.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/archived_kernel_audit.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/archived_milestone_preservation.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/archived_statement_checks.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/combined_kernel_audit.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_AffectedPartition.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_AlternatingGraph.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_Basic.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_BoundingBox.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_BoundingBoxCounterexamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_BoundingBoxExamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_BoundingBoxReconstruction.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_ComponentCardinality.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_Examples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_ExchangedArcGeometry.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_ExchangedCells.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_FiniteCardinality.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_FiniteCycles.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_GeometricExamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_GeometricSkeleton.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_GeometricSupport.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_JoinSplitExamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_JoinSplitIdentity.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_Lattice.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_LocalSurgery.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_Matching.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_OrbitCorrespondence.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_Phase2_All.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_Phase2_CurrentPermutation.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_Phase2_EntryPorts.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBox.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBoxExamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_Phase2_IntervalGeometry.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_Phase2_IntervalSupportReconstruction.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitch.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitchExamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstruction.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstructionExamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_Phase2_SegmentPermutation.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_Phase2_SwitchCompatibility.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_Phase2_SwitchFactorisation.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_ReconstructionBijection.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_ReconstructionConnectivity.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_ReconstructionExamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_SegmentExtraction.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_SegmentGeometry.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_SequentialRepairing.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_SurgeryComputation.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_TilingConnectivity.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_TruchetOrientation.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_TruchetTiles.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/compile_TurmiteLean_UnaffectedComponents.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/lake_version.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/lean_version.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly/verification_summary.json
git add -- docs/phase3_D5b4b_evidence/gates/G2/archive_readonly_verification.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/authorised_update_results.json
git add -- docs/phase3_D5b4b_evidence/gates/G2/combined_kernel_audit.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/compile_All.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/compile_GammaPieces.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/compile_GammaStar.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/compile_GammaStarExamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/compile_InteractionBlocks.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/compile_InteractionBlocksExamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/compile_LocalIncidence.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/compile_LocalIncidenceExamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/compile_RoutingHypergraph.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/compile_RoutingHypergraphExamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/lake_build.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/lake_version.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/lean_version.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/output_hashes.json
git add -- docs/phase3_D5b4b_evidence/gates/G2/phase3_build.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/phase3_declarations.json
git add -- docs/phase3_D5b4b_evidence/gates/G2/phase3_kernel_audit.txt
git add -- docs/phase3_D5b4b_evidence/gates/G2/physical_example_results.json
git add -- docs/phase3_D5b4b_evidence/gates/G2/probes/Phase3AllConstantChecks.lean
git add -- docs/phase3_D5b4b_evidence/gates/G2/probes/Phase3StatementChecks.lean
git add -- docs/phase3_D5b4b_evidence/gates/G2/probes/PreservedArchiveStatementChecks.lean
git add -- docs/phase3_D5b4b_evidence/gates/G2/probes/PreservedPhase2AllConstantChecks.lean
git add -- docs/phase3_D5b4b_evidence/gates/G2/probes/PreservedPhase2StatementChecks.lean
git add -- docs/phase3_D5b4b_evidence/gates/G2/verification_summary.json
git add -- docs/phase3_D5b4b_evidence/gates/G2/whitespace_checks.json
git add -- docs/phase3_D5b4b_evidence/gates/G3/D5b4b_all_constant_statements.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/D5b4b_declaration_statements.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/D5b4b_declarations.json
git add -- docs/phase3_D5b4b_evidence/gates/G3/D5b4b_generated_constants.json
git add -- docs/phase3_D5b4b_evidence/gates/G3/D5b4b_kernel_audit.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/D5b4b_theorem_statements.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/Phase3AllConstantChecks.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/Phase3StatementChecks.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/PreservedArchiveStatementChecks.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/PreservedPhase2AllConstantChecks.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/PreservedPhase2StatementChecks.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/ArchiveStatementChecks.lean
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/ArchiveStatementChecks.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/Phase2AllConstantChecks.lean
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/Phase2AllConstantChecks.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/Phase2StatementChecks.lean
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/Phase2StatementChecks.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/aggregate_build.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/archived_build.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/archived_kernel_audit.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/archived_milestone_preservation.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/archived_statement_checks.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/combined_kernel_audit.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_AffectedPartition.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_AlternatingGraph.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_Basic.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_BoundingBox.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_BoundingBoxCounterexamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_BoundingBoxExamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_BoundingBoxReconstruction.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_ComponentCardinality.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_Examples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_ExchangedArcGeometry.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_ExchangedCells.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_FiniteCardinality.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_FiniteCycles.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_GeometricExamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_GeometricSkeleton.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_GeometricSupport.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_JoinSplitExamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_JoinSplitIdentity.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_Lattice.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_LocalSurgery.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_Matching.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_OrbitCorrespondence.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_Phase2_All.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_Phase2_CurrentPermutation.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_Phase2_EntryPorts.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBox.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBoxExamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_Phase2_IntervalGeometry.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_Phase2_IntervalSupportReconstruction.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitch.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitchExamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstruction.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstructionExamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_Phase2_SegmentPermutation.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_Phase2_SwitchCompatibility.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_Phase2_SwitchFactorisation.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_ReconstructionBijection.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_ReconstructionConnectivity.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_ReconstructionExamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_SegmentExtraction.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_SegmentGeometry.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_SequentialRepairing.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_SurgeryComputation.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_TilingConnectivity.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_TruchetOrientation.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_TruchetTiles.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/compile_TurmiteLean_UnaffectedComponents.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/lake_version.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/lean_version.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly/verification_summary.json
git add -- docs/phase3_D5b4b_evidence/gates/G3/archive_readonly_verification.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/authorised_update_results.json
git add -- docs/phase3_D5b4b_evidence/gates/G3/combined_kernel_audit.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/compile_All.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/compile_CompanionIncidence.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/compile_GammaPhysicalExamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/compile_GammaPieces.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/compile_GammaStar.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/compile_GammaStarExamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/compile_InteractionBlocks.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/compile_InteractionBlocksExamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/compile_LocalIncidence.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/compile_LocalIncidenceExamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/compile_RoutingHypergraph.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/compile_RoutingHypergraphExamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/lake_build.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/lake_version.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/lean_version.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/output_hashes.json
git add -- docs/phase3_D5b4b_evidence/gates/G3/phase3_build.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/phase3_declarations.json
git add -- docs/phase3_D5b4b_evidence/gates/G3/phase3_kernel_audit.txt
git add -- docs/phase3_D5b4b_evidence/gates/G3/physical_example_results.json
git add -- docs/phase3_D5b4b_evidence/gates/G3/probes/Phase3AllConstantChecks.lean
git add -- docs/phase3_D5b4b_evidence/gates/G3/probes/Phase3StatementChecks.lean
git add -- docs/phase3_D5b4b_evidence/gates/G3/probes/PreservedArchiveStatementChecks.lean
git add -- docs/phase3_D5b4b_evidence/gates/G3/probes/PreservedPhase2AllConstantChecks.lean
git add -- docs/phase3_D5b4b_evidence/gates/G3/probes/PreservedPhase2StatementChecks.lean
git add -- docs/phase3_D5b4b_evidence/gates/G3/verification_summary.json
git add -- docs/phase3_D5b4b_evidence/gates/G3/whitespace_checks.json
git add -- docs/phase3_D5b4b_evidence/gates/G4/D5b4b_all_constant_statements.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/D5b4b_declaration_statements.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/D5b4b_declarations.json
git add -- docs/phase3_D5b4b_evidence/gates/G4/D5b4b_generated_constants.json
git add -- docs/phase3_D5b4b_evidence/gates/G4/D5b4b_kernel_audit.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/D5b4b_theorem_statements.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/Phase3AllConstantChecks.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/Phase3StatementChecks.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/PreservedArchiveStatementChecks.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/PreservedPhase2AllConstantChecks.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/PreservedPhase2StatementChecks.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/ArchiveStatementChecks.lean
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/ArchiveStatementChecks.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/Phase2AllConstantChecks.lean
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/Phase2AllConstantChecks.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/Phase2StatementChecks.lean
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/Phase2StatementChecks.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/aggregate_build.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/archived_build.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/archived_kernel_audit.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/archived_milestone_preservation.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/archived_statement_checks.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/combined_kernel_audit.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_AffectedPartition.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_AlternatingGraph.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_Basic.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_BoundingBox.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_BoundingBoxCounterexamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_BoundingBoxExamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_BoundingBoxReconstruction.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_ComponentCardinality.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_Examples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_ExchangedArcGeometry.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_ExchangedCells.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_FiniteCardinality.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_FiniteCycles.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_GeometricExamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_GeometricSkeleton.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_GeometricSupport.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_JoinSplitExamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_JoinSplitIdentity.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_Lattice.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_LocalSurgery.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_Matching.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_OrbitCorrespondence.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_Phase2_All.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_Phase2_CurrentPermutation.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_Phase2_EntryPorts.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBox.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBoxExamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_Phase2_IntervalGeometry.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_Phase2_IntervalSupportReconstruction.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitch.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitchExamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstruction.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstructionExamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_Phase2_SegmentPermutation.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_Phase2_SwitchCompatibility.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_Phase2_SwitchFactorisation.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_ReconstructionBijection.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_ReconstructionConnectivity.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_ReconstructionExamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_SegmentExtraction.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_SegmentGeometry.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_SequentialRepairing.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_SurgeryComputation.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_TilingConnectivity.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_TruchetOrientation.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_TruchetTiles.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/compile_TurmiteLean_UnaffectedComponents.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/lake_version.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/lean_version.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly/verification_summary.json
git add -- docs/phase3_D5b4b_evidence/gates/G4/archive_readonly_verification.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/authorised_update_results.json
git add -- docs/phase3_D5b4b_evidence/gates/G4/combined_kernel_audit.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/compile_All.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/compile_CompanionHypergraph.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/compile_CompanionIncidence.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/compile_GammaPhysicalExamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/compile_GammaPieces.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/compile_GammaStar.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/compile_GammaStarExamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/compile_InteractionBlocks.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/compile_InteractionBlocksExamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/compile_LocalIncidence.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/compile_LocalIncidenceExamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/compile_RoutingHypergraph.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/compile_RoutingHypergraphExamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/lake_build.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/lake_version.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/lean_version.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/output_hashes.json
git add -- docs/phase3_D5b4b_evidence/gates/G4/phase3_build.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/phase3_declarations.json
git add -- docs/phase3_D5b4b_evidence/gates/G4/phase3_kernel_audit.txt
git add -- docs/phase3_D5b4b_evidence/gates/G4/physical_example_results.json
git add -- docs/phase3_D5b4b_evidence/gates/G4/probes/Phase3AllConstantChecks.lean
git add -- docs/phase3_D5b4b_evidence/gates/G4/probes/Phase3StatementChecks.lean
git add -- docs/phase3_D5b4b_evidence/gates/G4/probes/PreservedArchiveStatementChecks.lean
git add -- docs/phase3_D5b4b_evidence/gates/G4/probes/PreservedPhase2AllConstantChecks.lean
git add -- docs/phase3_D5b4b_evidence/gates/G4/probes/PreservedPhase2StatementChecks.lean
git add -- docs/phase3_D5b4b_evidence/gates/G4/verification_summary.json
git add -- docs/phase3_D5b4b_evidence/gates/G4/whitespace_checks.json
git add -- docs/phase3_D5b4b_evidence/gates/G5/D5b4b_all_constant_statements.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/D5b4b_declaration_statements.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/D5b4b_declarations.json
git add -- docs/phase3_D5b4b_evidence/gates/G5/D5b4b_generated_constants.json
git add -- docs/phase3_D5b4b_evidence/gates/G5/D5b4b_kernel_audit.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/D5b4b_theorem_statements.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/Phase3AllConstantChecks.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/Phase3StatementChecks.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/PreservedArchiveStatementChecks.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/PreservedPhase2AllConstantChecks.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/PreservedPhase2StatementChecks.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/ArchiveStatementChecks.lean
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/ArchiveStatementChecks.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/Phase2AllConstantChecks.lean
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/Phase2AllConstantChecks.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/Phase2StatementChecks.lean
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/Phase2StatementChecks.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/aggregate_build.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/archived_build.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/archived_kernel_audit.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/archived_milestone_preservation.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/archived_statement_checks.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/combined_kernel_audit.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_AffectedPartition.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_AlternatingGraph.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_Basic.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_BoundingBox.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_BoundingBoxCounterexamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_BoundingBoxExamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_BoundingBoxReconstruction.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_ComponentCardinality.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_Examples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_ExchangedArcGeometry.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_ExchangedCells.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_FiniteCardinality.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_FiniteCycles.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_GeometricExamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_GeometricSkeleton.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_GeometricSupport.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_JoinSplitExamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_JoinSplitIdentity.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_Lattice.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_LocalSurgery.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_Matching.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_OrbitCorrespondence.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_Phase2_All.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_Phase2_CurrentPermutation.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_Phase2_EntryPorts.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBox.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBoxExamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_Phase2_IntervalGeometry.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_Phase2_IntervalSupportReconstruction.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitch.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitchExamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstruction.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstructionExamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_Phase2_SegmentPermutation.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_Phase2_SwitchCompatibility.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_Phase2_SwitchFactorisation.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_ReconstructionBijection.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_ReconstructionConnectivity.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_ReconstructionExamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_SegmentExtraction.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_SegmentGeometry.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_SequentialRepairing.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_SurgeryComputation.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_TilingConnectivity.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_TruchetOrientation.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_TruchetTiles.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/compile_TurmiteLean_UnaffectedComponents.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/lake_version.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/lean_version.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly/verification_summary.json
git add -- docs/phase3_D5b4b_evidence/gates/G5/archive_readonly_verification.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/authorised_update_results.json
git add -- docs/phase3_D5b4b_evidence/gates/G5/combined_kernel_audit.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/compile_All.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/compile_CompanionHypergraph.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/compile_CompanionIncidence.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/compile_GammaPhysicalExamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/compile_GammaPieces.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/compile_GammaStar.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/compile_GammaStarExamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/compile_InteractionBlocks.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/compile_InteractionBlocksExamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/compile_LocalIncidence.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/compile_LocalIncidenceExamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/compile_RoutingHypergraph.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/compile_RoutingHypergraphExamples.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/lake_build.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/lake_version.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/lean_version.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/output_hashes.json
git add -- docs/phase3_D5b4b_evidence/gates/G5/phase3_build.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/phase3_declarations.json
git add -- docs/phase3_D5b4b_evidence/gates/G5/phase3_kernel_audit.txt
git add -- docs/phase3_D5b4b_evidence/gates/G5/physical_example_results.json
git add -- docs/phase3_D5b4b_evidence/gates/G5/probes/Phase3AllConstantChecks.lean
git add -- docs/phase3_D5b4b_evidence/gates/G5/probes/Phase3StatementChecks.lean
git add -- docs/phase3_D5b4b_evidence/gates/G5/probes/PreservedArchiveStatementChecks.lean
git add -- docs/phase3_D5b4b_evidence/gates/G5/probes/PreservedPhase2AllConstantChecks.lean
git add -- docs/phase3_D5b4b_evidence/gates/G5/probes/PreservedPhase2StatementChecks.lean
git add -- docs/phase3_D5b4b_evidence/gates/G5/verification_summary.json
git add -- docs/phase3_D5b4b_evidence/gates/G5/whitespace_checks.json
git add -- docs/phase3_D5b4b_evidence/preflight_results.json
git add -- docs/phase3_D5b4b_evidence/preservation_manifest.json
git add -- docs/phase3_D5b4b_evidence/theorem_crosswalk.json
git add -- docs/phase3_D5b4b_report.md
git add -- docs/phase3_D5b4c_b_evidence/completion_results.json
git add -- docs/phase3_D5b4c_b_evidence/final/All.lean.authorised.diff
git add -- docs/phase3_D5b4c_b_evidence/final/D5b4c_b_all_constant_statements.txt
git add -- docs/phase3_D5b4c_b_evidence/final/D5b4c_b_declaration_statements.txt
git add -- docs/phase3_D5b4c_b_evidence/final/D5b4c_b_declarations.json
git add -- docs/phase3_D5b4c_b_evidence/final/D5b4c_b_generated_constants.json
git add -- docs/phase3_D5b4c_b_evidence/final/D5b4c_b_kernel_audit.txt
git add -- docs/phase3_D5b4c_b_evidence/final/D5b4c_b_theorem_statements.txt
git add -- docs/phase3_D5b4c_b_evidence/final/Phase3AllConstantChecks.txt
git add -- docs/phase3_D5b4c_b_evidence/final/Phase3StatementChecks.txt
git add -- docs/phase3_D5b4c_b_evidence/final/PreservedArchiveStatementChecks.txt
git add -- docs/phase3_D5b4c_b_evidence/final/PreservedPhase2AllConstantChecks.txt
git add -- docs/phase3_D5b4c_b_evidence/final/PreservedPhase2StatementChecks.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/ArchiveStatementChecks.lean
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/ArchiveStatementChecks.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/Phase2AllConstantChecks.lean
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/Phase2AllConstantChecks.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/Phase2StatementChecks.lean
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/Phase2StatementChecks.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/aggregate_build.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/archived_build.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/archived_kernel_audit.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/archived_milestone_preservation.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/archived_statement_checks.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/combined_kernel_audit.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_AffectedPartition.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_AlternatingGraph.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_Basic.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_BoundingBox.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_BoundingBoxCounterexamples.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_BoundingBoxExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_BoundingBoxReconstruction.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_ComponentCardinality.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_Examples.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_ExchangedArcGeometry.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_ExchangedCells.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_FiniteCardinality.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_FiniteCycles.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_GeometricExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_GeometricSkeleton.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_GeometricSupport.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_JoinSplitExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_JoinSplitIdentity.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_Lattice.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_LocalSurgery.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_Matching.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_OrbitCorrespondence.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_All.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_CurrentPermutation.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_EntryPorts.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBox.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBoxExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_IntervalGeometry.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_IntervalSupportReconstruction.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitch.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitchExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstruction.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstructionExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_SegmentPermutation.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_SwitchCompatibility.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_SwitchFactorisation.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_ReconstructionBijection.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_ReconstructionConnectivity.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_ReconstructionExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_SegmentExtraction.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_SegmentGeometry.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_SequentialRepairing.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_SurgeryComputation.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_TilingConnectivity.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_TruchetOrientation.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_TruchetTiles.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/compile_TurmiteLean_UnaffectedComponents.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/lake_version.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/lean_version.txt
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly/verification_summary.json
git add -- docs/phase3_D5b4c_b_evidence/final/archive_readonly_verification.txt
git add -- docs/phase3_D5b4c_b_evidence/final/authorised_update_results.json
git add -- docs/phase3_D5b4c_b_evidence/final/combined_kernel_audit.txt
git add -- docs/phase3_D5b4c_b_evidence/final/compile_All.txt
git add -- docs/phase3_D5b4c_b_evidence/final/compile_CompanionHypergraph.txt
git add -- docs/phase3_D5b4c_b_evidence/final/compile_CompanionIncidence.txt
git add -- docs/phase3_D5b4c_b_evidence/final/compile_GammaPhysicalExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/final/compile_GammaPieces.txt
git add -- docs/phase3_D5b4c_b_evidence/final/compile_GammaReturn.txt
git add -- docs/phase3_D5b4c_b_evidence/final/compile_GammaReturnExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/final/compile_GammaReturnFactorisation.txt
git add -- docs/phase3_D5b4c_b_evidence/final/compile_GammaReturnFactorisationExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/final/compile_GammaReturnOrbitExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/final/compile_GammaReturnOrbits.txt
git add -- docs/phase3_D5b4c_b_evidence/final/compile_GammaSlotExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/final/compile_GammaSlots.txt
git add -- docs/phase3_D5b4c_b_evidence/final/compile_GammaStar.txt
git add -- docs/phase3_D5b4c_b_evidence/final/compile_GammaStarExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/final/compile_InteractionBlocks.txt
git add -- docs/phase3_D5b4c_b_evidence/final/compile_InteractionBlocksExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/final/compile_LocalIncidence.txt
git add -- docs/phase3_D5b4c_b_evidence/final/compile_LocalIncidenceExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/final/compile_RoutingHypergraph.txt
git add -- docs/phase3_D5b4c_b_evidence/final/compile_RoutingHypergraphExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/final/lake_build.txt
git add -- docs/phase3_D5b4c_b_evidence/final/lake_version.txt
git add -- docs/phase3_D5b4c_b_evidence/final/lean_version.txt
git add -- docs/phase3_D5b4c_b_evidence/final/output_hashes.json
git add -- docs/phase3_D5b4c_b_evidence/final/phase3_build.txt
git add -- docs/phase3_D5b4c_b_evidence/final/phase3_declarations.json
git add -- docs/phase3_D5b4c_b_evidence/final/phase3_kernel_audit.txt
git add -- docs/phase3_D5b4c_b_evidence/final/physical_example_results.json
git add -- docs/phase3_D5b4c_b_evidence/final/probes/Phase3AllConstantChecks.lean
git add -- docs/phase3_D5b4c_b_evidence/final/probes/Phase3StatementChecks.lean
git add -- docs/phase3_D5b4c_b_evidence/final/probes/PreservedArchiveStatementChecks.lean
git add -- docs/phase3_D5b4c_b_evidence/final/probes/PreservedPhase2AllConstantChecks.lean
git add -- docs/phase3_D5b4c_b_evidence/final/probes/PreservedPhase2StatementChecks.lean
git add -- docs/phase3_D5b4c_b_evidence/final/source_snapshot/TurmiteLean/Phase3/All.lean
git add -- docs/phase3_D5b4c_b_evidence/final/source_snapshot/TurmiteLean/Phase3/CompanionHypergraph.lean
git add -- docs/phase3_D5b4c_b_evidence/final/source_snapshot/TurmiteLean/Phase3/CompanionIncidence.lean
git add -- docs/phase3_D5b4c_b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaPhysicalExamples.lean
git add -- docs/phase3_D5b4c_b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaPieces.lean
git add -- docs/phase3_D5b4c_b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaReturn.lean
git add -- docs/phase3_D5b4c_b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaReturnExamples.lean
git add -- docs/phase3_D5b4c_b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaReturnFactorisation.lean
git add -- docs/phase3_D5b4c_b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean
git add -- docs/phase3_D5b4c_b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaReturnOrbitExamples.lean
git add -- docs/phase3_D5b4c_b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaReturnOrbits.lean
git add -- docs/phase3_D5b4c_b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaSlotExamples.lean
git add -- docs/phase3_D5b4c_b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaSlots.lean
git add -- docs/phase3_D5b4c_b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaStar.lean
git add -- docs/phase3_D5b4c_b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaStarExamples.lean
git add -- docs/phase3_D5b4c_b_evidence/final/source_snapshot/TurmiteLean/Phase3/InteractionBlocks.lean
git add -- docs/phase3_D5b4c_b_evidence/final/source_snapshot/TurmiteLean/Phase3/InteractionBlocksExamples.lean
git add -- docs/phase3_D5b4c_b_evidence/final/source_snapshot/TurmiteLean/Phase3/LocalIncidence.lean
git add -- docs/phase3_D5b4c_b_evidence/final/source_snapshot/TurmiteLean/Phase3/LocalIncidenceExamples.lean
git add -- docs/phase3_D5b4c_b_evidence/final/source_snapshot/TurmiteLean/Phase3/RoutingHypergraph.lean
git add -- docs/phase3_D5b4c_b_evidence/final/source_snapshot/TurmiteLean/Phase3/RoutingHypergraphExamples.lean
git add -- docs/phase3_D5b4c_b_evidence/final/source_snapshot/scripts/phase3/verify_D5b4c.py
git add -- docs/phase3_D5b4c_b_evidence/final/source_snapshot/scripts/verify_phase3.sh
git add -- docs/phase3_D5b4c_b_evidence/final/verification_summary.json
git add -- docs/phase3_D5b4c_b_evidence/final/verify_phase3.sh.authorised.diff
git add -- docs/phase3_D5b4c_b_evidence/final/whitespace_checks.json
git add -- docs/phase3_D5b4c_b_evidence/gates/R1/verification_summary.json
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/All.lean.authorised.diff
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/D5b4c_b_all_constant_statements.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/D5b4c_b_declaration_statements.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/D5b4c_b_declarations.json
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/D5b4c_b_generated_constants.json
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/D5b4c_b_kernel_audit.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/D5b4c_b_theorem_statements.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/Phase3AllConstantChecks.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/Phase3StatementChecks.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/PreservedArchiveStatementChecks.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/PreservedPhase2AllConstantChecks.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/PreservedPhase2StatementChecks.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/ArchiveStatementChecks.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/ArchiveStatementChecks.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/Phase2AllConstantChecks.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/Phase2AllConstantChecks.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/Phase2StatementChecks.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/Phase2StatementChecks.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/aggregate_build.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/archived_build.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/archived_kernel_audit.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/archived_milestone_preservation.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/archived_statement_checks.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/combined_kernel_audit.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_AffectedPartition.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_AlternatingGraph.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_Basic.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_BoundingBox.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_BoundingBoxCounterexamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_BoundingBoxExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_BoundingBoxReconstruction.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_ComponentCardinality.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_Examples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_ExchangedArcGeometry.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_ExchangedCells.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_FiniteCardinality.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_FiniteCycles.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_GeometricExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_GeometricSkeleton.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_GeometricSupport.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_JoinSplitExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_JoinSplitIdentity.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_Lattice.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_LocalSurgery.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_Matching.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_OrbitCorrespondence.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_Phase2_All.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_Phase2_CurrentPermutation.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_Phase2_EntryPorts.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBox.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBoxExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_Phase2_IntervalGeometry.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_Phase2_IntervalSupportReconstruction.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitch.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitchExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstruction.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstructionExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_Phase2_SegmentPermutation.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_Phase2_SwitchCompatibility.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_Phase2_SwitchFactorisation.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_ReconstructionBijection.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_ReconstructionConnectivity.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_ReconstructionExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_SegmentExtraction.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_SegmentGeometry.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_SequentialRepairing.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_SurgeryComputation.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_TilingConnectivity.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_TruchetOrientation.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_TruchetTiles.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/compile_TurmiteLean_UnaffectedComponents.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/lake_version.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/lean_version.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly/verification_summary.json
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/archive_readonly_verification.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/authorised_update_results.json
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/combined_kernel_audit.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/compile_All.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/compile_CompanionHypergraph.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/compile_CompanionIncidence.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/compile_GammaPhysicalExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/compile_GammaPieces.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/compile_GammaSlotExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/compile_GammaSlots.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/compile_GammaStar.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/compile_GammaStarExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/compile_InteractionBlocks.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/compile_InteractionBlocksExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/compile_LocalIncidence.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/compile_LocalIncidenceExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/compile_RoutingHypergraph.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/compile_RoutingHypergraphExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/lake_build.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/lake_version.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/lean_version.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/output_hashes.json
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/phase3_build.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/phase3_declarations.json
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/phase3_kernel_audit.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/physical_example_results.json
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/probes/Phase3AllConstantChecks.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/probes/Phase3StatementChecks.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/probes/PreservedArchiveStatementChecks.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/probes/PreservedPhase2AllConstantChecks.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/probes/PreservedPhase2StatementChecks.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/source_snapshot/TurmiteLean/Phase3/All.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/source_snapshot/TurmiteLean/Phase3/CompanionHypergraph.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/source_snapshot/TurmiteLean/Phase3/CompanionIncidence.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/source_snapshot/TurmiteLean/Phase3/GammaPhysicalExamples.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/source_snapshot/TurmiteLean/Phase3/GammaPieces.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/source_snapshot/TurmiteLean/Phase3/GammaSlotExamples.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/source_snapshot/TurmiteLean/Phase3/GammaSlots.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/source_snapshot/TurmiteLean/Phase3/GammaStar.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/source_snapshot/TurmiteLean/Phase3/GammaStarExamples.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/source_snapshot/TurmiteLean/Phase3/InteractionBlocks.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/source_snapshot/TurmiteLean/Phase3/InteractionBlocksExamples.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/source_snapshot/TurmiteLean/Phase3/LocalIncidence.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/source_snapshot/TurmiteLean/Phase3/LocalIncidenceExamples.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/source_snapshot/TurmiteLean/Phase3/RoutingHypergraph.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/source_snapshot/TurmiteLean/Phase3/RoutingHypergraphExamples.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/source_snapshot/scripts/phase3/verify_D5b4c.py
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/source_snapshot/scripts/verify_phase3.sh
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/verification_summary.json
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/verify_phase3.sh.authorised.diff
git add -- docs/phase3_D5b4c_b_evidence/gates/R1_pass/whitespace_checks.json
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/All.lean.authorised.diff
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/D5b4c_b_all_constant_statements.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/D5b4c_b_declaration_statements.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/D5b4c_b_declarations.json
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/D5b4c_b_generated_constants.json
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/D5b4c_b_kernel_audit.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/D5b4c_b_theorem_statements.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/Phase3AllConstantChecks.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/Phase3StatementChecks.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/PreservedArchiveStatementChecks.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/PreservedPhase2AllConstantChecks.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/PreservedPhase2StatementChecks.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/ArchiveStatementChecks.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/ArchiveStatementChecks.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/Phase2AllConstantChecks.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/Phase2AllConstantChecks.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/Phase2StatementChecks.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/Phase2StatementChecks.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/aggregate_build.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/archived_build.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/archived_kernel_audit.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/archived_milestone_preservation.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/archived_statement_checks.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/combined_kernel_audit.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_AffectedPartition.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_AlternatingGraph.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_Basic.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_BoundingBox.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_BoundingBoxCounterexamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_BoundingBoxExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_BoundingBoxReconstruction.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_ComponentCardinality.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_Examples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_ExchangedArcGeometry.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_ExchangedCells.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_FiniteCardinality.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_FiniteCycles.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_GeometricExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_GeometricSkeleton.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_GeometricSupport.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_JoinSplitExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_JoinSplitIdentity.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_Lattice.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_LocalSurgery.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_Matching.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_OrbitCorrespondence.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_Phase2_All.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_Phase2_CurrentPermutation.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_Phase2_EntryPorts.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBox.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBoxExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_Phase2_IntervalGeometry.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_Phase2_IntervalSupportReconstruction.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitch.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitchExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstruction.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstructionExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_Phase2_SegmentPermutation.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_Phase2_SwitchCompatibility.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_Phase2_SwitchFactorisation.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_ReconstructionBijection.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_ReconstructionConnectivity.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_ReconstructionExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_SegmentExtraction.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_SegmentGeometry.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_SequentialRepairing.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_SurgeryComputation.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_TilingConnectivity.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_TruchetOrientation.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_TruchetTiles.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/compile_TurmiteLean_UnaffectedComponents.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/lake_version.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/lean_version.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly/verification_summary.json
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/archive_readonly_verification.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/authorised_update_results.json
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/combined_kernel_audit.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/compile_All.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/compile_CompanionHypergraph.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/compile_CompanionIncidence.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/compile_GammaPhysicalExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/compile_GammaPieces.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/compile_GammaReturn.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/compile_GammaReturnExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/compile_GammaSlotExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/compile_GammaSlots.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/compile_GammaStar.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/compile_GammaStarExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/compile_InteractionBlocks.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/compile_InteractionBlocksExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/compile_LocalIncidence.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/compile_LocalIncidenceExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/compile_RoutingHypergraph.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/compile_RoutingHypergraphExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/lake_build.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/lake_version.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/lean_version.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/output_hashes.json
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/phase3_build.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/phase3_declarations.json
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/phase3_kernel_audit.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/physical_example_results.json
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/probes/Phase3AllConstantChecks.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/probes/Phase3StatementChecks.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/probes/PreservedArchiveStatementChecks.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/probes/PreservedPhase2AllConstantChecks.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/probes/PreservedPhase2StatementChecks.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/source_snapshot/TurmiteLean/Phase3/All.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/source_snapshot/TurmiteLean/Phase3/CompanionHypergraph.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/source_snapshot/TurmiteLean/Phase3/CompanionIncidence.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/source_snapshot/TurmiteLean/Phase3/GammaPhysicalExamples.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/source_snapshot/TurmiteLean/Phase3/GammaPieces.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/source_snapshot/TurmiteLean/Phase3/GammaReturn.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/source_snapshot/TurmiteLean/Phase3/GammaReturnExamples.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/source_snapshot/TurmiteLean/Phase3/GammaSlotExamples.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/source_snapshot/TurmiteLean/Phase3/GammaSlots.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/source_snapshot/TurmiteLean/Phase3/GammaStar.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/source_snapshot/TurmiteLean/Phase3/GammaStarExamples.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/source_snapshot/TurmiteLean/Phase3/InteractionBlocks.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/source_snapshot/TurmiteLean/Phase3/InteractionBlocksExamples.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/source_snapshot/TurmiteLean/Phase3/LocalIncidence.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/source_snapshot/TurmiteLean/Phase3/LocalIncidenceExamples.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/source_snapshot/TurmiteLean/Phase3/RoutingHypergraph.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/source_snapshot/TurmiteLean/Phase3/RoutingHypergraphExamples.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/source_snapshot/scripts/phase3/verify_D5b4c.py
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/source_snapshot/scripts/verify_phase3.sh
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/verification_summary.json
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/verify_phase3.sh.authorised.diff
git add -- docs/phase3_D5b4c_b_evidence/gates/R2/whitespace_checks.json
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/All.lean.authorised.diff
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/D5b4c_b_all_constant_statements.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/D5b4c_b_declaration_statements.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/D5b4c_b_declarations.json
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/D5b4c_b_generated_constants.json
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/D5b4c_b_kernel_audit.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/D5b4c_b_theorem_statements.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/Phase3AllConstantChecks.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/Phase3StatementChecks.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/PreservedArchiveStatementChecks.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/PreservedPhase2AllConstantChecks.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/PreservedPhase2StatementChecks.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/ArchiveStatementChecks.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/ArchiveStatementChecks.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/Phase2AllConstantChecks.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/Phase2AllConstantChecks.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/Phase2StatementChecks.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/Phase2StatementChecks.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/aggregate_build.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/archived_build.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/archived_kernel_audit.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/archived_milestone_preservation.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/archived_statement_checks.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/combined_kernel_audit.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_AffectedPartition.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_AlternatingGraph.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_Basic.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_BoundingBox.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_BoundingBoxCounterexamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_BoundingBoxExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_BoundingBoxReconstruction.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_ComponentCardinality.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_Examples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_ExchangedArcGeometry.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_ExchangedCells.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_FiniteCardinality.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_FiniteCycles.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_GeometricExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_GeometricSkeleton.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_GeometricSupport.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_JoinSplitExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_JoinSplitIdentity.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_Lattice.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_LocalSurgery.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_Matching.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_OrbitCorrespondence.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_Phase2_All.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_Phase2_CurrentPermutation.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_Phase2_EntryPorts.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBox.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBoxExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_Phase2_IntervalGeometry.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_Phase2_IntervalSupportReconstruction.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitch.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitchExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstruction.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstructionExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_Phase2_SegmentPermutation.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_Phase2_SwitchCompatibility.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_Phase2_SwitchFactorisation.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_ReconstructionBijection.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_ReconstructionConnectivity.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_ReconstructionExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_SegmentExtraction.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_SegmentGeometry.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_SequentialRepairing.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_SurgeryComputation.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_TilingConnectivity.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_TruchetOrientation.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_TruchetTiles.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/compile_TurmiteLean_UnaffectedComponents.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/lake_version.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/lean_version.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly/verification_summary.json
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/archive_readonly_verification.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/authorised_update_results.json
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/combined_kernel_audit.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/compile_All.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/compile_CompanionHypergraph.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/compile_CompanionIncidence.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/compile_GammaPhysicalExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/compile_GammaPieces.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/compile_GammaReturn.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/compile_GammaReturnExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/compile_GammaReturnFactorisation.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/compile_GammaReturnFactorisationExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/compile_GammaSlotExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/compile_GammaSlots.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/compile_GammaStar.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/compile_GammaStarExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/compile_InteractionBlocks.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/compile_InteractionBlocksExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/compile_LocalIncidence.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/compile_LocalIncidenceExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/compile_RoutingHypergraph.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/compile_RoutingHypergraphExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/lake_build.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/lake_version.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/lean_version.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/output_hashes.json
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/phase3_build.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/phase3_declarations.json
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/phase3_kernel_audit.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/physical_example_results.json
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/probes/Phase3AllConstantChecks.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/probes/Phase3StatementChecks.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/probes/PreservedArchiveStatementChecks.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/probes/PreservedPhase2AllConstantChecks.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/probes/PreservedPhase2StatementChecks.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/source_snapshot/TurmiteLean/Phase3/All.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/source_snapshot/TurmiteLean/Phase3/CompanionHypergraph.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/source_snapshot/TurmiteLean/Phase3/CompanionIncidence.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/source_snapshot/TurmiteLean/Phase3/GammaPhysicalExamples.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/source_snapshot/TurmiteLean/Phase3/GammaPieces.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/source_snapshot/TurmiteLean/Phase3/GammaReturn.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/source_snapshot/TurmiteLean/Phase3/GammaReturnExamples.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/source_snapshot/TurmiteLean/Phase3/GammaReturnFactorisation.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/source_snapshot/TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/source_snapshot/TurmiteLean/Phase3/GammaSlotExamples.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/source_snapshot/TurmiteLean/Phase3/GammaSlots.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/source_snapshot/TurmiteLean/Phase3/GammaStar.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/source_snapshot/TurmiteLean/Phase3/GammaStarExamples.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/source_snapshot/TurmiteLean/Phase3/InteractionBlocks.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/source_snapshot/TurmiteLean/Phase3/InteractionBlocksExamples.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/source_snapshot/TurmiteLean/Phase3/LocalIncidence.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/source_snapshot/TurmiteLean/Phase3/LocalIncidenceExamples.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/source_snapshot/TurmiteLean/Phase3/RoutingHypergraph.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/source_snapshot/TurmiteLean/Phase3/RoutingHypergraphExamples.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/source_snapshot/scripts/phase3/verify_D5b4c.py
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/source_snapshot/scripts/verify_phase3.sh
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/verification_summary.json
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/verify_phase3.sh.authorised.diff
git add -- docs/phase3_D5b4c_b_evidence/gates/R3/whitespace_checks.json
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/All.lean.authorised.diff
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/D5b4c_b_all_constant_statements.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/D5b4c_b_declaration_statements.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/D5b4c_b_declarations.json
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/D5b4c_b_generated_constants.json
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/D5b4c_b_kernel_audit.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/D5b4c_b_theorem_statements.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/Phase3AllConstantChecks.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/Phase3StatementChecks.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/PreservedArchiveStatementChecks.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/PreservedPhase2AllConstantChecks.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/PreservedPhase2StatementChecks.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/ArchiveStatementChecks.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/ArchiveStatementChecks.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/Phase2AllConstantChecks.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/Phase2AllConstantChecks.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/Phase2StatementChecks.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/Phase2StatementChecks.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/aggregate_build.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/archived_build.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/archived_kernel_audit.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/archived_milestone_preservation.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/archived_statement_checks.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/combined_kernel_audit.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_AffectedPartition.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_AlternatingGraph.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_Basic.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_BoundingBox.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_BoundingBoxCounterexamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_BoundingBoxExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_BoundingBoxReconstruction.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_ComponentCardinality.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_Examples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_ExchangedArcGeometry.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_ExchangedCells.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_FiniteCardinality.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_FiniteCycles.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_GeometricExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_GeometricSkeleton.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_GeometricSupport.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_JoinSplitExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_JoinSplitIdentity.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_Lattice.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_LocalSurgery.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_Matching.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_OrbitCorrespondence.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_Phase2_All.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_Phase2_CurrentPermutation.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_Phase2_EntryPorts.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBox.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBoxExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_Phase2_IntervalGeometry.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_Phase2_IntervalSupportReconstruction.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitch.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitchExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstruction.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstructionExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_Phase2_SegmentPermutation.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_Phase2_SwitchCompatibility.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_Phase2_SwitchFactorisation.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_ReconstructionBijection.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_ReconstructionConnectivity.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_ReconstructionExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_SegmentExtraction.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_SegmentGeometry.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_SequentialRepairing.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_SurgeryComputation.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_TilingConnectivity.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_TruchetOrientation.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_TruchetTiles.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/compile_TurmiteLean_UnaffectedComponents.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/lake_version.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/lean_version.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly/verification_summary.json
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/archive_readonly_verification.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/authorised_update_results.json
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/combined_kernel_audit.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/compile_All.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/compile_CompanionHypergraph.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/compile_CompanionIncidence.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/compile_GammaPhysicalExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/compile_GammaPieces.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/compile_GammaReturn.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/compile_GammaReturnExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/compile_GammaReturnFactorisation.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/compile_GammaReturnFactorisationExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/compile_GammaReturnOrbitExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/compile_GammaReturnOrbits.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/compile_GammaSlotExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/compile_GammaSlots.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/compile_GammaStar.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/compile_GammaStarExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/compile_InteractionBlocks.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/compile_InteractionBlocksExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/compile_LocalIncidence.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/compile_LocalIncidenceExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/compile_RoutingHypergraph.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/compile_RoutingHypergraphExamples.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/lake_build.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/lake_version.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/lean_version.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/output_hashes.json
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/phase3_build.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/phase3_declarations.json
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/phase3_kernel_audit.txt
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/physical_example_results.json
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/probes/Phase3AllConstantChecks.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/probes/Phase3StatementChecks.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/probes/PreservedArchiveStatementChecks.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/probes/PreservedPhase2AllConstantChecks.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/probes/PreservedPhase2StatementChecks.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/source_snapshot/TurmiteLean/Phase3/All.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/source_snapshot/TurmiteLean/Phase3/CompanionHypergraph.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/source_snapshot/TurmiteLean/Phase3/CompanionIncidence.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/source_snapshot/TurmiteLean/Phase3/GammaPhysicalExamples.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/source_snapshot/TurmiteLean/Phase3/GammaPieces.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/source_snapshot/TurmiteLean/Phase3/GammaReturn.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/source_snapshot/TurmiteLean/Phase3/GammaReturnExamples.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/source_snapshot/TurmiteLean/Phase3/GammaReturnFactorisation.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/source_snapshot/TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/source_snapshot/TurmiteLean/Phase3/GammaReturnOrbitExamples.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/source_snapshot/TurmiteLean/Phase3/GammaReturnOrbits.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/source_snapshot/TurmiteLean/Phase3/GammaSlotExamples.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/source_snapshot/TurmiteLean/Phase3/GammaSlots.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/source_snapshot/TurmiteLean/Phase3/GammaStar.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/source_snapshot/TurmiteLean/Phase3/GammaStarExamples.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/source_snapshot/TurmiteLean/Phase3/InteractionBlocks.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/source_snapshot/TurmiteLean/Phase3/InteractionBlocksExamples.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/source_snapshot/TurmiteLean/Phase3/LocalIncidence.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/source_snapshot/TurmiteLean/Phase3/LocalIncidenceExamples.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/source_snapshot/TurmiteLean/Phase3/RoutingHypergraph.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/source_snapshot/TurmiteLean/Phase3/RoutingHypergraphExamples.lean
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/source_snapshot/scripts/phase3/verify_D5b4c.py
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/source_snapshot/scripts/verify_phase3.sh
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/verification_summary.json
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/verify_phase3.sh.authorised.diff
git add -- docs/phase3_D5b4c_b_evidence/gates/R4/whitespace_checks.json
git add -- docs/phase3_D5b4c_b_evidence/preflight_results.json
git add -- docs/phase3_D5b4c_b_evidence/preservation_manifest.json
git add -- docs/phase3_D5b4c_b_report.md
git add -- docs/phase3_D5b4c_gamma_return_specification.md
git add -- docs/phase3_D5b4c_implementation_plan.md
git add -- docs/phase3_D5b5a_geometric_specification.md
git add -- docs/phase3_D5b5a_implementation_plan.md
git add -- docs/phase3_D5b5b_evidence/completion/output_hashes.json
git add -- docs/phase3_D5b5b_evidence/completion/per_gate_integrity.json
git add -- docs/phase3_D5b5b_evidence/completion/project_file_hashes.json
git add -- docs/phase3_D5b5b_evidence/completion/scope_and_git_state.json
git add -- docs/phase3_D5b5b_evidence/completion/verification_summary.json
git add -- docs/phase3_D5b5b_evidence/final/All.lean.authorised.diff
git add -- docs/phase3_D5b5b_evidence/final/D5b5b_all_constant_statements.txt
git add -- docs/phase3_D5b5b_evidence/final/D5b5b_declaration_statements.txt
git add -- docs/phase3_D5b5b_evidence/final/D5b5b_declarations.json
git add -- docs/phase3_D5b5b_evidence/final/D5b5b_generated_constants.json
git add -- docs/phase3_D5b5b_evidence/final/D5b5b_kernel_audit.txt
git add -- docs/phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt
git add -- docs/phase3_D5b5b_evidence/final/Phase3AllConstantChecks.txt
git add -- docs/phase3_D5b5b_evidence/final/Phase3StatementChecks.txt
git add -- docs/phase3_D5b5b_evidence/final/PreservedArchiveStatementChecks.txt
git add -- docs/phase3_D5b5b_evidence/final/PreservedPhase2AllConstantChecks.txt
git add -- docs/phase3_D5b5b_evidence/final/PreservedPhase2StatementChecks.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/ArchiveStatementChecks.lean
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/ArchiveStatementChecks.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/Phase2AllConstantChecks.lean
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/Phase2AllConstantChecks.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/Phase2StatementChecks.lean
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/Phase2StatementChecks.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/aggregate_build.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/archived_build.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/archived_kernel_audit.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/archived_milestone_preservation.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/archived_statement_checks.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/combined_kernel_audit.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_AffectedPartition.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_AlternatingGraph.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_Basic.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_BoundingBox.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_BoundingBoxCounterexamples.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_BoundingBoxExamples.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_BoundingBoxReconstruction.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_ComponentCardinality.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_Examples.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_ExchangedArcGeometry.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_ExchangedCells.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_FiniteCardinality.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_FiniteCycles.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_GeometricExamples.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_GeometricSkeleton.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_GeometricSupport.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_JoinSplitExamples.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_JoinSplitIdentity.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_Lattice.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_LocalSurgery.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_Matching.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_OrbitCorrespondence.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_All.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_CurrentPermutation.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_EntryPorts.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBox.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBoxExamples.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_IntervalGeometry.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_IntervalSupportReconstruction.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitch.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitchExamples.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstruction.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstructionExamples.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_SegmentPermutation.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_SwitchCompatibility.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_Phase2_SwitchFactorisation.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_ReconstructionBijection.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_ReconstructionConnectivity.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_ReconstructionExamples.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_SegmentExtraction.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_SegmentGeometry.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_SequentialRepairing.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_SurgeryComputation.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_TilingConnectivity.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_TruchetOrientation.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_TruchetTiles.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/compile_TurmiteLean_UnaffectedComponents.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/lake_version.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/lean_version.txt
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly/verification_summary.json
git add -- docs/phase3_D5b5b_evidence/final/archive_readonly_verification.txt
git add -- docs/phase3_D5b5b_evidence/final/authorised_update_results.json
git add -- docs/phase3_D5b5b_evidence/final/combined_kernel_audit.txt
git add -- docs/phase3_D5b5b_evidence/final/compile_All.txt
git add -- docs/phase3_D5b5b_evidence/final/compile_CompanionHypergraph.txt
git add -- docs/phase3_D5b5b_evidence/final/compile_CompanionIncidence.txt
git add -- docs/phase3_D5b5b_evidence/final/compile_GammaFlankingBounds.txt
git add -- docs/phase3_D5b5b_evidence/final/compile_GammaFlankingExamples.txt
git add -- docs/phase3_D5b5b_evidence/final/compile_GammaGrowthBinExamples.txt
git add -- docs/phase3_D5b5b_evidence/final/compile_GammaGrowthBins.txt
git add -- docs/phase3_D5b5b_evidence/final/compile_GammaPhysicalExamples.txt
git add -- docs/phase3_D5b5b_evidence/final/compile_GammaPieces.txt
git add -- docs/phase3_D5b5b_evidence/final/compile_GammaReturn.txt
git add -- docs/phase3_D5b5b_evidence/final/compile_GammaReturnBoundingBox.txt
git add -- docs/phase3_D5b5b_evidence/final/compile_GammaReturnBoxExamples.txt
git add -- docs/phase3_D5b5b_evidence/final/compile_GammaReturnExamples.txt
git add -- docs/phase3_D5b5b_evidence/final/compile_GammaReturnFactorisation.txt
git add -- docs/phase3_D5b5b_evidence/final/compile_GammaReturnFactorisationExamples.txt
git add -- docs/phase3_D5b5b_evidence/final/compile_GammaReturnOrbitExamples.txt
git add -- docs/phase3_D5b5b_evidence/final/compile_GammaReturnOrbits.txt
git add -- docs/phase3_D5b5b_evidence/final/compile_GammaReturnSupport.txt
git add -- docs/phase3_D5b5b_evidence/final/compile_GammaReturnSupportExamples.txt
git add -- docs/phase3_D5b5b_evidence/final/compile_GammaSlotExamples.txt
git add -- docs/phase3_D5b5b_evidence/final/compile_GammaSlots.txt
git add -- docs/phase3_D5b5b_evidence/final/compile_GammaStar.txt
git add -- docs/phase3_D5b5b_evidence/final/compile_GammaStarExamples.txt
git add -- docs/phase3_D5b5b_evidence/final/compile_InteractionBlocks.txt
git add -- docs/phase3_D5b5b_evidence/final/compile_InteractionBlocksExamples.txt
git add -- docs/phase3_D5b5b_evidence/final/compile_LocalIncidence.txt
git add -- docs/phase3_D5b5b_evidence/final/compile_LocalIncidenceExamples.txt
git add -- docs/phase3_D5b5b_evidence/final/compile_RoutingHypergraph.txt
git add -- docs/phase3_D5b5b_evidence/final/compile_RoutingHypergraphExamples.txt
git add -- docs/phase3_D5b5b_evidence/final/lake_build.txt
git add -- docs/phase3_D5b5b_evidence/final/lake_version.txt
git add -- docs/phase3_D5b5b_evidence/final/lean_version.txt
git add -- docs/phase3_D5b5b_evidence/final/output_hashes.json
git add -- docs/phase3_D5b5b_evidence/final/phase3_build.txt
git add -- docs/phase3_D5b5b_evidence/final/phase3_declarations.json
git add -- docs/phase3_D5b5b_evidence/final/phase3_kernel_audit.txt
git add -- docs/phase3_D5b5b_evidence/final/physical_example_results.json
git add -- docs/phase3_D5b5b_evidence/final/probes/Phase3AllConstantChecks.lean
git add -- docs/phase3_D5b5b_evidence/final/probes/Phase3StatementChecks.lean
git add -- docs/phase3_D5b5b_evidence/final/probes/PreservedArchiveStatementChecks.lean
git add -- docs/phase3_D5b5b_evidence/final/probes/PreservedPhase2AllConstantChecks.lean
git add -- docs/phase3_D5b5b_evidence/final/probes/PreservedPhase2StatementChecks.lean
git add -- docs/phase3_D5b5b_evidence/final/source_snapshot/TurmiteLean/Phase3/All.lean
git add -- docs/phase3_D5b5b_evidence/final/source_snapshot/TurmiteLean/Phase3/CompanionHypergraph.lean
git add -- docs/phase3_D5b5b_evidence/final/source_snapshot/TurmiteLean/Phase3/CompanionIncidence.lean
git add -- docs/phase3_D5b5b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaFlankingBounds.lean
git add -- docs/phase3_D5b5b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaFlankingExamples.lean
git add -- docs/phase3_D5b5b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaGrowthBinExamples.lean
git add -- docs/phase3_D5b5b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaGrowthBins.lean
git add -- docs/phase3_D5b5b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaPhysicalExamples.lean
git add -- docs/phase3_D5b5b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaPieces.lean
git add -- docs/phase3_D5b5b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaReturn.lean
git add -- docs/phase3_D5b5b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaReturnBoundingBox.lean
git add -- docs/phase3_D5b5b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaReturnBoxExamples.lean
git add -- docs/phase3_D5b5b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaReturnExamples.lean
git add -- docs/phase3_D5b5b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaReturnFactorisation.lean
git add -- docs/phase3_D5b5b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean
git add -- docs/phase3_D5b5b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaReturnOrbitExamples.lean
git add -- docs/phase3_D5b5b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaReturnOrbits.lean
git add -- docs/phase3_D5b5b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaReturnSupport.lean
git add -- docs/phase3_D5b5b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaReturnSupportExamples.lean
git add -- docs/phase3_D5b5b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaSlotExamples.lean
git add -- docs/phase3_D5b5b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaSlots.lean
git add -- docs/phase3_D5b5b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaStar.lean
git add -- docs/phase3_D5b5b_evidence/final/source_snapshot/TurmiteLean/Phase3/GammaStarExamples.lean
git add -- docs/phase3_D5b5b_evidence/final/source_snapshot/TurmiteLean/Phase3/InteractionBlocks.lean
git add -- docs/phase3_D5b5b_evidence/final/source_snapshot/TurmiteLean/Phase3/InteractionBlocksExamples.lean
git add -- docs/phase3_D5b5b_evidence/final/source_snapshot/TurmiteLean/Phase3/LocalIncidence.lean
git add -- docs/phase3_D5b5b_evidence/final/source_snapshot/TurmiteLean/Phase3/LocalIncidenceExamples.lean
git add -- docs/phase3_D5b5b_evidence/final/source_snapshot/TurmiteLean/Phase3/RoutingHypergraph.lean
git add -- docs/phase3_D5b5b_evidence/final/source_snapshot/TurmiteLean/Phase3/RoutingHypergraphExamples.lean
git add -- docs/phase3_D5b5b_evidence/final/source_snapshot/scripts/phase3/verify_D5b5.py
git add -- docs/phase3_D5b5b_evidence/final/source_snapshot/scripts/verify_phase3.sh
git add -- docs/phase3_D5b5b_evidence/final/verification_summary.json
git add -- docs/phase3_D5b5b_evidence/final/verify_phase3.sh.authorised.diff
git add -- docs/phase3_D5b5b_evidence/final/whitespace_checks.json
git add -- docs/phase3_D5b5b_evidence/gates/S1/All.lean.authorised.diff
git add -- docs/phase3_D5b5b_evidence/gates/S1/D5b5b_all_constant_statements.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/D5b5b_declaration_statements.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/D5b5b_declarations.json
git add -- docs/phase3_D5b5b_evidence/gates/S1/D5b5b_generated_constants.json
git add -- docs/phase3_D5b5b_evidence/gates/S1/D5b5b_kernel_audit.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/D5b5b_theorem_statements.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/Phase3AllConstantChecks.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/Phase3StatementChecks.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/PreservedArchiveStatementChecks.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/PreservedPhase2AllConstantChecks.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/PreservedPhase2StatementChecks.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/ArchiveStatementChecks.lean
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/ArchiveStatementChecks.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/Phase2AllConstantChecks.lean
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/Phase2AllConstantChecks.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/Phase2StatementChecks.lean
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/Phase2StatementChecks.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/aggregate_build.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/archived_build.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/archived_kernel_audit.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/archived_milestone_preservation.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/archived_statement_checks.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/combined_kernel_audit.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_AffectedPartition.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_AlternatingGraph.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_Basic.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_BoundingBox.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_BoundingBoxCounterexamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_BoundingBoxExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_BoundingBoxReconstruction.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_ComponentCardinality.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_Examples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_ExchangedArcGeometry.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_ExchangedCells.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_FiniteCardinality.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_FiniteCycles.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_GeometricExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_GeometricSkeleton.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_GeometricSupport.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_JoinSplitExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_JoinSplitIdentity.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_Lattice.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_LocalSurgery.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_Matching.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_OrbitCorrespondence.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_Phase2_All.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_Phase2_CurrentPermutation.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_Phase2_EntryPorts.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBox.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBoxExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_Phase2_IntervalGeometry.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_Phase2_IntervalSupportReconstruction.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitch.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitchExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstruction.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstructionExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_Phase2_SegmentPermutation.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_Phase2_SwitchCompatibility.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_Phase2_SwitchFactorisation.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_ReconstructionBijection.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_ReconstructionConnectivity.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_ReconstructionExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_SegmentExtraction.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_SegmentGeometry.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_SequentialRepairing.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_SurgeryComputation.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_TilingConnectivity.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_TruchetOrientation.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_TruchetTiles.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/compile_TurmiteLean_UnaffectedComponents.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/lake_version.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/lean_version.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly/verification_summary.json
git add -- docs/phase3_D5b5b_evidence/gates/S1/archive_readonly_verification.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/authorised_update_results.json
git add -- docs/phase3_D5b5b_evidence/gates/S1/combined_kernel_audit.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/compile_All.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/compile_CompanionHypergraph.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/compile_CompanionIncidence.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/compile_GammaPhysicalExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/compile_GammaPieces.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/compile_GammaReturn.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/compile_GammaReturnExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/compile_GammaReturnFactorisation.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/compile_GammaReturnFactorisationExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/compile_GammaReturnOrbitExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/compile_GammaReturnOrbits.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/compile_GammaReturnSupport.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/compile_GammaReturnSupportExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/compile_GammaSlotExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/compile_GammaSlots.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/compile_GammaStar.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/compile_GammaStarExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/compile_InteractionBlocks.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/compile_InteractionBlocksExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/compile_LocalIncidence.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/compile_LocalIncidenceExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/compile_RoutingHypergraph.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/compile_RoutingHypergraphExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/lake_build.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/lake_version.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/lean_version.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/output_hashes.json
git add -- docs/phase3_D5b5b_evidence/gates/S1/phase3_build.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/phase3_declarations.json
git add -- docs/phase3_D5b5b_evidence/gates/S1/phase3_kernel_audit.txt
git add -- docs/phase3_D5b5b_evidence/gates/S1/physical_example_results.json
git add -- docs/phase3_D5b5b_evidence/gates/S1/probes/Phase3AllConstantChecks.lean
git add -- docs/phase3_D5b5b_evidence/gates/S1/probes/Phase3StatementChecks.lean
git add -- docs/phase3_D5b5b_evidence/gates/S1/probes/PreservedArchiveStatementChecks.lean
git add -- docs/phase3_D5b5b_evidence/gates/S1/probes/PreservedPhase2AllConstantChecks.lean
git add -- docs/phase3_D5b5b_evidence/gates/S1/probes/PreservedPhase2StatementChecks.lean
git add -- docs/phase3_D5b5b_evidence/gates/S1/source_snapshot/TurmiteLean/Phase3/All.lean
git add -- docs/phase3_D5b5b_evidence/gates/S1/source_snapshot/TurmiteLean/Phase3/CompanionHypergraph.lean
git add -- docs/phase3_D5b5b_evidence/gates/S1/source_snapshot/TurmiteLean/Phase3/CompanionIncidence.lean
git add -- docs/phase3_D5b5b_evidence/gates/S1/source_snapshot/TurmiteLean/Phase3/GammaPhysicalExamples.lean
git add -- docs/phase3_D5b5b_evidence/gates/S1/source_snapshot/TurmiteLean/Phase3/GammaPieces.lean
git add -- docs/phase3_D5b5b_evidence/gates/S1/source_snapshot/TurmiteLean/Phase3/GammaReturn.lean
git add -- docs/phase3_D5b5b_evidence/gates/S1/source_snapshot/TurmiteLean/Phase3/GammaReturnExamples.lean
git add -- docs/phase3_D5b5b_evidence/gates/S1/source_snapshot/TurmiteLean/Phase3/GammaReturnFactorisation.lean
git add -- docs/phase3_D5b5b_evidence/gates/S1/source_snapshot/TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean
git add -- docs/phase3_D5b5b_evidence/gates/S1/source_snapshot/TurmiteLean/Phase3/GammaReturnOrbitExamples.lean
git add -- docs/phase3_D5b5b_evidence/gates/S1/source_snapshot/TurmiteLean/Phase3/GammaReturnOrbits.lean
git add -- docs/phase3_D5b5b_evidence/gates/S1/source_snapshot/TurmiteLean/Phase3/GammaReturnSupport.lean
git add -- docs/phase3_D5b5b_evidence/gates/S1/source_snapshot/TurmiteLean/Phase3/GammaReturnSupportExamples.lean
git add -- docs/phase3_D5b5b_evidence/gates/S1/source_snapshot/TurmiteLean/Phase3/GammaSlotExamples.lean
git add -- docs/phase3_D5b5b_evidence/gates/S1/source_snapshot/TurmiteLean/Phase3/GammaSlots.lean
git add -- docs/phase3_D5b5b_evidence/gates/S1/source_snapshot/TurmiteLean/Phase3/GammaStar.lean
git add -- docs/phase3_D5b5b_evidence/gates/S1/source_snapshot/TurmiteLean/Phase3/GammaStarExamples.lean
git add -- docs/phase3_D5b5b_evidence/gates/S1/source_snapshot/TurmiteLean/Phase3/InteractionBlocks.lean
git add -- docs/phase3_D5b5b_evidence/gates/S1/source_snapshot/TurmiteLean/Phase3/InteractionBlocksExamples.lean
git add -- docs/phase3_D5b5b_evidence/gates/S1/source_snapshot/TurmiteLean/Phase3/LocalIncidence.lean
git add -- docs/phase3_D5b5b_evidence/gates/S1/source_snapshot/TurmiteLean/Phase3/LocalIncidenceExamples.lean
git add -- docs/phase3_D5b5b_evidence/gates/S1/source_snapshot/TurmiteLean/Phase3/RoutingHypergraph.lean
git add -- docs/phase3_D5b5b_evidence/gates/S1/source_snapshot/TurmiteLean/Phase3/RoutingHypergraphExamples.lean
git add -- docs/phase3_D5b5b_evidence/gates/S1/source_snapshot/scripts/phase3/verify_D5b5.py
git add -- docs/phase3_D5b5b_evidence/gates/S1/source_snapshot/scripts/verify_phase3.sh
git add -- docs/phase3_D5b5b_evidence/gates/S1/verification_summary.json
git add -- docs/phase3_D5b5b_evidence/gates/S1/verify_phase3.sh.authorised.diff
git add -- docs/phase3_D5b5b_evidence/gates/S1/whitespace_checks.json
git add -- docs/phase3_D5b5b_evidence/gates/S2/All.lean.authorised.diff
git add -- docs/phase3_D5b5b_evidence/gates/S2/D5b5b_all_constant_statements.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/D5b5b_declaration_statements.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/D5b5b_declarations.json
git add -- docs/phase3_D5b5b_evidence/gates/S2/D5b5b_generated_constants.json
git add -- docs/phase3_D5b5b_evidence/gates/S2/D5b5b_kernel_audit.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/D5b5b_theorem_statements.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/Phase3AllConstantChecks.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/Phase3StatementChecks.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/PreservedArchiveStatementChecks.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/PreservedPhase2AllConstantChecks.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/PreservedPhase2StatementChecks.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/ArchiveStatementChecks.lean
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/ArchiveStatementChecks.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/Phase2AllConstantChecks.lean
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/Phase2AllConstantChecks.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/Phase2StatementChecks.lean
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/Phase2StatementChecks.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/aggregate_build.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/archived_build.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/archived_kernel_audit.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/archived_milestone_preservation.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/archived_statement_checks.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/combined_kernel_audit.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_AffectedPartition.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_AlternatingGraph.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_Basic.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_BoundingBox.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_BoundingBoxCounterexamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_BoundingBoxExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_BoundingBoxReconstruction.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_ComponentCardinality.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_Examples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_ExchangedArcGeometry.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_ExchangedCells.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_FiniteCardinality.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_FiniteCycles.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_GeometricExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_GeometricSkeleton.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_GeometricSupport.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_JoinSplitExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_JoinSplitIdentity.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_Lattice.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_LocalSurgery.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_Matching.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_OrbitCorrespondence.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_Phase2_All.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_Phase2_CurrentPermutation.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_Phase2_EntryPorts.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBox.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBoxExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_Phase2_IntervalGeometry.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_Phase2_IntervalSupportReconstruction.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitch.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitchExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstruction.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstructionExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_Phase2_SegmentPermutation.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_Phase2_SwitchCompatibility.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_Phase2_SwitchFactorisation.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_ReconstructionBijection.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_ReconstructionConnectivity.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_ReconstructionExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_SegmentExtraction.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_SegmentGeometry.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_SequentialRepairing.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_SurgeryComputation.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_TilingConnectivity.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_TruchetOrientation.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_TruchetTiles.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/compile_TurmiteLean_UnaffectedComponents.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/lake_version.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/lean_version.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly/verification_summary.json
git add -- docs/phase3_D5b5b_evidence/gates/S2/archive_readonly_verification.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/authorised_update_results.json
git add -- docs/phase3_D5b5b_evidence/gates/S2/combined_kernel_audit.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/compile_All.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/compile_CompanionHypergraph.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/compile_CompanionIncidence.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/compile_GammaPhysicalExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/compile_GammaPieces.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/compile_GammaReturn.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/compile_GammaReturnBoundingBox.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/compile_GammaReturnBoxExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/compile_GammaReturnExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/compile_GammaReturnFactorisation.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/compile_GammaReturnFactorisationExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/compile_GammaReturnOrbitExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/compile_GammaReturnOrbits.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/compile_GammaReturnSupport.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/compile_GammaReturnSupportExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/compile_GammaSlotExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/compile_GammaSlots.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/compile_GammaStar.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/compile_GammaStarExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/compile_InteractionBlocks.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/compile_InteractionBlocksExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/compile_LocalIncidence.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/compile_LocalIncidenceExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/compile_RoutingHypergraph.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/compile_RoutingHypergraphExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/lake_build.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/lake_version.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/lean_version.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/output_hashes.json
git add -- docs/phase3_D5b5b_evidence/gates/S2/phase3_build.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/phase3_declarations.json
git add -- docs/phase3_D5b5b_evidence/gates/S2/phase3_kernel_audit.txt
git add -- docs/phase3_D5b5b_evidence/gates/S2/physical_example_results.json
git add -- docs/phase3_D5b5b_evidence/gates/S2/probes/Phase3AllConstantChecks.lean
git add -- docs/phase3_D5b5b_evidence/gates/S2/probes/Phase3StatementChecks.lean
git add -- docs/phase3_D5b5b_evidence/gates/S2/probes/PreservedArchiveStatementChecks.lean
git add -- docs/phase3_D5b5b_evidence/gates/S2/probes/PreservedPhase2AllConstantChecks.lean
git add -- docs/phase3_D5b5b_evidence/gates/S2/probes/PreservedPhase2StatementChecks.lean
git add -- docs/phase3_D5b5b_evidence/gates/S2/source_snapshot/TurmiteLean/Phase3/All.lean
git add -- docs/phase3_D5b5b_evidence/gates/S2/source_snapshot/TurmiteLean/Phase3/CompanionHypergraph.lean
git add -- docs/phase3_D5b5b_evidence/gates/S2/source_snapshot/TurmiteLean/Phase3/CompanionIncidence.lean
git add -- docs/phase3_D5b5b_evidence/gates/S2/source_snapshot/TurmiteLean/Phase3/GammaPhysicalExamples.lean
git add -- docs/phase3_D5b5b_evidence/gates/S2/source_snapshot/TurmiteLean/Phase3/GammaPieces.lean
git add -- docs/phase3_D5b5b_evidence/gates/S2/source_snapshot/TurmiteLean/Phase3/GammaReturn.lean
git add -- docs/phase3_D5b5b_evidence/gates/S2/source_snapshot/TurmiteLean/Phase3/GammaReturnBoundingBox.lean
git add -- docs/phase3_D5b5b_evidence/gates/S2/source_snapshot/TurmiteLean/Phase3/GammaReturnBoxExamples.lean
git add -- docs/phase3_D5b5b_evidence/gates/S2/source_snapshot/TurmiteLean/Phase3/GammaReturnExamples.lean
git add -- docs/phase3_D5b5b_evidence/gates/S2/source_snapshot/TurmiteLean/Phase3/GammaReturnFactorisation.lean
git add -- docs/phase3_D5b5b_evidence/gates/S2/source_snapshot/TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean
git add -- docs/phase3_D5b5b_evidence/gates/S2/source_snapshot/TurmiteLean/Phase3/GammaReturnOrbitExamples.lean
git add -- docs/phase3_D5b5b_evidence/gates/S2/source_snapshot/TurmiteLean/Phase3/GammaReturnOrbits.lean
git add -- docs/phase3_D5b5b_evidence/gates/S2/source_snapshot/TurmiteLean/Phase3/GammaReturnSupport.lean
git add -- docs/phase3_D5b5b_evidence/gates/S2/source_snapshot/TurmiteLean/Phase3/GammaReturnSupportExamples.lean
git add -- docs/phase3_D5b5b_evidence/gates/S2/source_snapshot/TurmiteLean/Phase3/GammaSlotExamples.lean
git add -- docs/phase3_D5b5b_evidence/gates/S2/source_snapshot/TurmiteLean/Phase3/GammaSlots.lean
git add -- docs/phase3_D5b5b_evidence/gates/S2/source_snapshot/TurmiteLean/Phase3/GammaStar.lean
git add -- docs/phase3_D5b5b_evidence/gates/S2/source_snapshot/TurmiteLean/Phase3/GammaStarExamples.lean
git add -- docs/phase3_D5b5b_evidence/gates/S2/source_snapshot/TurmiteLean/Phase3/InteractionBlocks.lean
git add -- docs/phase3_D5b5b_evidence/gates/S2/source_snapshot/TurmiteLean/Phase3/InteractionBlocksExamples.lean
git add -- docs/phase3_D5b5b_evidence/gates/S2/source_snapshot/TurmiteLean/Phase3/LocalIncidence.lean
git add -- docs/phase3_D5b5b_evidence/gates/S2/source_snapshot/TurmiteLean/Phase3/LocalIncidenceExamples.lean
git add -- docs/phase3_D5b5b_evidence/gates/S2/source_snapshot/TurmiteLean/Phase3/RoutingHypergraph.lean
git add -- docs/phase3_D5b5b_evidence/gates/S2/source_snapshot/TurmiteLean/Phase3/RoutingHypergraphExamples.lean
git add -- docs/phase3_D5b5b_evidence/gates/S2/source_snapshot/scripts/phase3/verify_D5b5.py
git add -- docs/phase3_D5b5b_evidence/gates/S2/source_snapshot/scripts/verify_phase3.sh
git add -- docs/phase3_D5b5b_evidence/gates/S2/verification_summary.json
git add -- docs/phase3_D5b5b_evidence/gates/S2/verify_phase3.sh.authorised.diff
git add -- docs/phase3_D5b5b_evidence/gates/S2/whitespace_checks.json
git add -- docs/phase3_D5b5b_evidence/gates/S3/All.lean.authorised.diff
git add -- docs/phase3_D5b5b_evidence/gates/S3/D5b5b_all_constant_statements.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/D5b5b_declaration_statements.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/D5b5b_declarations.json
git add -- docs/phase3_D5b5b_evidence/gates/S3/D5b5b_generated_constants.json
git add -- docs/phase3_D5b5b_evidence/gates/S3/D5b5b_kernel_audit.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/D5b5b_theorem_statements.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/Phase3AllConstantChecks.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/Phase3StatementChecks.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/PreservedArchiveStatementChecks.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/PreservedPhase2AllConstantChecks.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/PreservedPhase2StatementChecks.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/ArchiveStatementChecks.lean
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/ArchiveStatementChecks.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/Phase2AllConstantChecks.lean
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/Phase2AllConstantChecks.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/Phase2StatementChecks.lean
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/Phase2StatementChecks.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/aggregate_build.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/archived_build.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/archived_kernel_audit.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/archived_milestone_preservation.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/archived_statement_checks.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/combined_kernel_audit.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_AffectedPartition.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_AlternatingGraph.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_Basic.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_BoundingBox.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_BoundingBoxCounterexamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_BoundingBoxExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_BoundingBoxReconstruction.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_ComponentCardinality.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_Examples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_ExchangedArcGeometry.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_ExchangedCells.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_FiniteCardinality.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_FiniteCycles.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_GeometricExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_GeometricSkeleton.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_GeometricSupport.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_JoinSplitExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_JoinSplitIdentity.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_Lattice.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_LocalSurgery.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_Matching.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_OrbitCorrespondence.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_Phase2_All.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_Phase2_CurrentPermutation.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_Phase2_EntryPorts.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBox.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBoxExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_Phase2_IntervalGeometry.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_Phase2_IntervalSupportReconstruction.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitch.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitchExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstruction.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstructionExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_Phase2_SegmentPermutation.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_Phase2_SwitchCompatibility.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_Phase2_SwitchFactorisation.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_ReconstructionBijection.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_ReconstructionConnectivity.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_ReconstructionExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_SegmentExtraction.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_SegmentGeometry.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_SequentialRepairing.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_SurgeryComputation.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_TilingConnectivity.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_TruchetOrientation.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_TruchetTiles.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/compile_TurmiteLean_UnaffectedComponents.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/lake_version.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/lean_version.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly/verification_summary.json
git add -- docs/phase3_D5b5b_evidence/gates/S3/archive_readonly_verification.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/authorised_update_results.json
git add -- docs/phase3_D5b5b_evidence/gates/S3/combined_kernel_audit.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/compile_All.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/compile_CompanionHypergraph.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/compile_CompanionIncidence.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/compile_GammaFlankingBounds.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/compile_GammaFlankingExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/compile_GammaPhysicalExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/compile_GammaPieces.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/compile_GammaReturn.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/compile_GammaReturnBoundingBox.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/compile_GammaReturnBoxExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/compile_GammaReturnExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/compile_GammaReturnFactorisation.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/compile_GammaReturnFactorisationExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/compile_GammaReturnOrbitExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/compile_GammaReturnOrbits.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/compile_GammaReturnSupport.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/compile_GammaReturnSupportExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/compile_GammaSlotExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/compile_GammaSlots.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/compile_GammaStar.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/compile_GammaStarExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/compile_InteractionBlocks.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/compile_InteractionBlocksExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/compile_LocalIncidence.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/compile_LocalIncidenceExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/compile_RoutingHypergraph.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/compile_RoutingHypergraphExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/lake_build.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/lake_version.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/lean_version.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/output_hashes.json
git add -- docs/phase3_D5b5b_evidence/gates/S3/phase3_build.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/phase3_declarations.json
git add -- docs/phase3_D5b5b_evidence/gates/S3/phase3_kernel_audit.txt
git add -- docs/phase3_D5b5b_evidence/gates/S3/physical_example_results.json
git add -- docs/phase3_D5b5b_evidence/gates/S3/probes/Phase3AllConstantChecks.lean
git add -- docs/phase3_D5b5b_evidence/gates/S3/probes/Phase3StatementChecks.lean
git add -- docs/phase3_D5b5b_evidence/gates/S3/probes/PreservedArchiveStatementChecks.lean
git add -- docs/phase3_D5b5b_evidence/gates/S3/probes/PreservedPhase2AllConstantChecks.lean
git add -- docs/phase3_D5b5b_evidence/gates/S3/probes/PreservedPhase2StatementChecks.lean
git add -- docs/phase3_D5b5b_evidence/gates/S3/source_snapshot/TurmiteLean/Phase3/All.lean
git add -- docs/phase3_D5b5b_evidence/gates/S3/source_snapshot/TurmiteLean/Phase3/CompanionHypergraph.lean
git add -- docs/phase3_D5b5b_evidence/gates/S3/source_snapshot/TurmiteLean/Phase3/CompanionIncidence.lean
git add -- docs/phase3_D5b5b_evidence/gates/S3/source_snapshot/TurmiteLean/Phase3/GammaFlankingBounds.lean
git add -- docs/phase3_D5b5b_evidence/gates/S3/source_snapshot/TurmiteLean/Phase3/GammaFlankingExamples.lean
git add -- docs/phase3_D5b5b_evidence/gates/S3/source_snapshot/TurmiteLean/Phase3/GammaPhysicalExamples.lean
git add -- docs/phase3_D5b5b_evidence/gates/S3/source_snapshot/TurmiteLean/Phase3/GammaPieces.lean
git add -- docs/phase3_D5b5b_evidence/gates/S3/source_snapshot/TurmiteLean/Phase3/GammaReturn.lean
git add -- docs/phase3_D5b5b_evidence/gates/S3/source_snapshot/TurmiteLean/Phase3/GammaReturnBoundingBox.lean
git add -- docs/phase3_D5b5b_evidence/gates/S3/source_snapshot/TurmiteLean/Phase3/GammaReturnBoxExamples.lean
git add -- docs/phase3_D5b5b_evidence/gates/S3/source_snapshot/TurmiteLean/Phase3/GammaReturnExamples.lean
git add -- docs/phase3_D5b5b_evidence/gates/S3/source_snapshot/TurmiteLean/Phase3/GammaReturnFactorisation.lean
git add -- docs/phase3_D5b5b_evidence/gates/S3/source_snapshot/TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean
git add -- docs/phase3_D5b5b_evidence/gates/S3/source_snapshot/TurmiteLean/Phase3/GammaReturnOrbitExamples.lean
git add -- docs/phase3_D5b5b_evidence/gates/S3/source_snapshot/TurmiteLean/Phase3/GammaReturnOrbits.lean
git add -- docs/phase3_D5b5b_evidence/gates/S3/source_snapshot/TurmiteLean/Phase3/GammaReturnSupport.lean
git add -- docs/phase3_D5b5b_evidence/gates/S3/source_snapshot/TurmiteLean/Phase3/GammaReturnSupportExamples.lean
git add -- docs/phase3_D5b5b_evidence/gates/S3/source_snapshot/TurmiteLean/Phase3/GammaSlotExamples.lean
git add -- docs/phase3_D5b5b_evidence/gates/S3/source_snapshot/TurmiteLean/Phase3/GammaSlots.lean
git add -- docs/phase3_D5b5b_evidence/gates/S3/source_snapshot/TurmiteLean/Phase3/GammaStar.lean
git add -- docs/phase3_D5b5b_evidence/gates/S3/source_snapshot/TurmiteLean/Phase3/GammaStarExamples.lean
git add -- docs/phase3_D5b5b_evidence/gates/S3/source_snapshot/TurmiteLean/Phase3/InteractionBlocks.lean
git add -- docs/phase3_D5b5b_evidence/gates/S3/source_snapshot/TurmiteLean/Phase3/InteractionBlocksExamples.lean
git add -- docs/phase3_D5b5b_evidence/gates/S3/source_snapshot/TurmiteLean/Phase3/LocalIncidence.lean
git add -- docs/phase3_D5b5b_evidence/gates/S3/source_snapshot/TurmiteLean/Phase3/LocalIncidenceExamples.lean
git add -- docs/phase3_D5b5b_evidence/gates/S3/source_snapshot/TurmiteLean/Phase3/RoutingHypergraph.lean
git add -- docs/phase3_D5b5b_evidence/gates/S3/source_snapshot/TurmiteLean/Phase3/RoutingHypergraphExamples.lean
git add -- docs/phase3_D5b5b_evidence/gates/S3/source_snapshot/scripts/phase3/verify_D5b5.py
git add -- docs/phase3_D5b5b_evidence/gates/S3/source_snapshot/scripts/verify_phase3.sh
git add -- docs/phase3_D5b5b_evidence/gates/S3/verification_summary.json
git add -- docs/phase3_D5b5b_evidence/gates/S3/verify_phase3.sh.authorised.diff
git add -- docs/phase3_D5b5b_evidence/gates/S3/whitespace_checks.json
git add -- docs/phase3_D5b5b_evidence/gates/S4/D5b5b_declaration_statements.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4/D5b5b_declarations.json
git add -- docs/phase3_D5b5b_evidence/gates/S4/D5b5b_theorem_statements.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4/Phase3StatementChecks.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4/combined_kernel_audit.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4/compile_All.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4/compile_CompanionHypergraph.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4/compile_CompanionIncidence.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4/compile_GammaFlankingBounds.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4/compile_GammaFlankingExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4/compile_GammaGrowthBinExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4/compile_GammaGrowthBins.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4/compile_GammaPhysicalExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4/compile_GammaPieces.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4/compile_GammaReturn.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4/compile_GammaReturnBoundingBox.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4/compile_GammaReturnBoxExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4/compile_GammaReturnExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4/compile_GammaReturnFactorisation.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4/compile_GammaReturnFactorisationExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4/compile_GammaReturnOrbitExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4/compile_GammaReturnOrbits.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4/compile_GammaReturnSupport.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4/compile_GammaReturnSupportExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4/compile_GammaSlotExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4/compile_GammaSlots.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4/compile_GammaStar.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4/compile_GammaStarExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4/compile_InteractionBlocks.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4/compile_InteractionBlocksExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4/compile_LocalIncidence.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4/compile_LocalIncidenceExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4/compile_RoutingHypergraph.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4/compile_RoutingHypergraphExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4/lake_build.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4/lake_version.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4/lean_version.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4/phase3_build.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4/phase3_declarations.json
git add -- docs/phase3_D5b5b_evidence/gates/S4/probes/Phase3StatementChecks.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/TurmiteLean/Phase3/All.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/TurmiteLean/Phase3/CompanionHypergraph.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/TurmiteLean/Phase3/CompanionIncidence.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/TurmiteLean/Phase3/GammaFlankingBounds.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/TurmiteLean/Phase3/GammaFlankingExamples.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/TurmiteLean/Phase3/GammaGrowthBinExamples.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/TurmiteLean/Phase3/GammaGrowthBins.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/TurmiteLean/Phase3/GammaPhysicalExamples.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/TurmiteLean/Phase3/GammaPieces.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/TurmiteLean/Phase3/GammaReturn.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/TurmiteLean/Phase3/GammaReturnBoundingBox.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/TurmiteLean/Phase3/GammaReturnBoxExamples.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/TurmiteLean/Phase3/GammaReturnExamples.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/TurmiteLean/Phase3/GammaReturnFactorisation.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/TurmiteLean/Phase3/GammaReturnOrbitExamples.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/TurmiteLean/Phase3/GammaReturnOrbits.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/TurmiteLean/Phase3/GammaReturnSupport.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/TurmiteLean/Phase3/GammaReturnSupportExamples.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/TurmiteLean/Phase3/GammaSlotExamples.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/TurmiteLean/Phase3/GammaSlots.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/TurmiteLean/Phase3/GammaStar.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/TurmiteLean/Phase3/GammaStarExamples.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/TurmiteLean/Phase3/InteractionBlocks.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/TurmiteLean/Phase3/InteractionBlocksExamples.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/TurmiteLean/Phase3/LocalIncidence.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/TurmiteLean/Phase3/LocalIncidenceExamples.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/TurmiteLean/Phase3/RoutingHypergraph.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/TurmiteLean/Phase3/RoutingHypergraphExamples.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/scripts/phase3/verify_D5b5.py
git add -- docs/phase3_D5b5b_evidence/gates/S4/source_snapshot/scripts/verify_phase3.sh
git add -- docs/phase3_D5b5b_evidence/gates/S4/verification_summary.json
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/All.lean.authorised.diff
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/D5b5b_all_constant_statements.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/D5b5b_declaration_statements.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/D5b5b_declarations.json
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/D5b5b_generated_constants.json
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/D5b5b_kernel_audit.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/D5b5b_theorem_statements.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/Phase3AllConstantChecks.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/Phase3StatementChecks.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/PreservedArchiveStatementChecks.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/PreservedPhase2AllConstantChecks.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/PreservedPhase2StatementChecks.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/ArchiveStatementChecks.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/ArchiveStatementChecks.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/Phase2AllConstantChecks.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/Phase2AllConstantChecks.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/Phase2StatementChecks.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/Phase2StatementChecks.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/aggregate_build.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/archived_build.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/archived_kernel_audit.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/archived_milestone_preservation.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/archived_statement_checks.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/combined_kernel_audit.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_AffectedPartition.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_AlternatingGraph.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_Basic.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_BoundingBox.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_BoundingBoxCounterexamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_BoundingBoxExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_BoundingBoxReconstruction.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_ComponentCardinality.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_Examples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_ExchangedArcGeometry.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_ExchangedCells.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_FiniteCardinality.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_FiniteCycles.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_GeometricExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_GeometricSkeleton.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_GeometricSupport.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_JoinSplitExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_JoinSplitIdentity.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_Lattice.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_LocalSurgery.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_Matching.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_OrbitCorrespondence.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_Phase2_All.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_Phase2_CurrentPermutation.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_Phase2_EntryPorts.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBox.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBoxExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_Phase2_IntervalGeometry.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_Phase2_IntervalSupportReconstruction.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitch.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_Phase2_LocalSwitchExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstruction.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_Phase2_OrbitReconstructionExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_Phase2_SegmentPermutation.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_Phase2_SwitchCompatibility.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_Phase2_SwitchFactorisation.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_ReconstructionBijection.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_ReconstructionConnectivity.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_ReconstructionExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_SegmentExtraction.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_SegmentGeometry.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_SequentialRepairing.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_SurgeryComputation.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_TilingConnectivity.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_TruchetOrientation.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_TruchetTiles.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/compile_TurmiteLean_UnaffectedComponents.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/lake_version.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/lean_version.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly/verification_summary.json
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/archive_readonly_verification.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/authorised_update_results.json
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/combined_kernel_audit.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/compile_All.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/compile_CompanionHypergraph.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/compile_CompanionIncidence.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/compile_GammaFlankingBounds.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/compile_GammaFlankingExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/compile_GammaGrowthBinExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/compile_GammaGrowthBins.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/compile_GammaPhysicalExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/compile_GammaPieces.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/compile_GammaReturn.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/compile_GammaReturnBoundingBox.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/compile_GammaReturnBoxExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/compile_GammaReturnExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/compile_GammaReturnFactorisation.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/compile_GammaReturnFactorisationExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/compile_GammaReturnOrbitExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/compile_GammaReturnOrbits.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/compile_GammaReturnSupport.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/compile_GammaReturnSupportExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/compile_GammaSlotExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/compile_GammaSlots.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/compile_GammaStar.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/compile_GammaStarExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/compile_InteractionBlocks.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/compile_InteractionBlocksExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/compile_LocalIncidence.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/compile_LocalIncidenceExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/compile_RoutingHypergraph.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/compile_RoutingHypergraphExamples.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/lake_build.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/lake_version.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/lean_version.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/output_hashes.json
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/phase3_build.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/phase3_declarations.json
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/phase3_kernel_audit.txt
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/physical_example_results.json
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/probes/Phase3AllConstantChecks.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/probes/Phase3StatementChecks.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/probes/PreservedArchiveStatementChecks.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/probes/PreservedPhase2AllConstantChecks.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/probes/PreservedPhase2StatementChecks.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/TurmiteLean/Phase3/All.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/TurmiteLean/Phase3/CompanionHypergraph.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/TurmiteLean/Phase3/CompanionIncidence.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/TurmiteLean/Phase3/GammaFlankingBounds.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/TurmiteLean/Phase3/GammaFlankingExamples.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/TurmiteLean/Phase3/GammaGrowthBinExamples.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/TurmiteLean/Phase3/GammaGrowthBins.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/TurmiteLean/Phase3/GammaPhysicalExamples.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/TurmiteLean/Phase3/GammaPieces.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/TurmiteLean/Phase3/GammaReturn.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/TurmiteLean/Phase3/GammaReturnBoundingBox.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/TurmiteLean/Phase3/GammaReturnBoxExamples.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/TurmiteLean/Phase3/GammaReturnExamples.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/TurmiteLean/Phase3/GammaReturnFactorisation.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/TurmiteLean/Phase3/GammaReturnFactorisationExamples.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/TurmiteLean/Phase3/GammaReturnOrbitExamples.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/TurmiteLean/Phase3/GammaReturnOrbits.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/TurmiteLean/Phase3/GammaReturnSupport.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/TurmiteLean/Phase3/GammaReturnSupportExamples.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/TurmiteLean/Phase3/GammaSlotExamples.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/TurmiteLean/Phase3/GammaSlots.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/TurmiteLean/Phase3/GammaStar.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/TurmiteLean/Phase3/GammaStarExamples.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/TurmiteLean/Phase3/InteractionBlocks.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/TurmiteLean/Phase3/InteractionBlocksExamples.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/TurmiteLean/Phase3/LocalIncidence.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/TurmiteLean/Phase3/LocalIncidenceExamples.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/TurmiteLean/Phase3/RoutingHypergraph.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/TurmiteLean/Phase3/RoutingHypergraphExamples.lean
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/scripts/phase3/verify_D5b5.py
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/source_snapshot/scripts/verify_phase3.sh
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/verification_summary.json
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/verify_phase3.sh.authorised.diff
git add -- docs/phase3_D5b5b_evidence/gates/S4_retry1/whitespace_checks.json
git add -- docs/phase3_D5b5b_evidence/preservation_manifest.json
git add -- docs/phase3_D5b5b_evidence/theorem_specification_crosswalk.json
git add -- docs/phase3_D5b5b_report.md
git add -- docs/phase3_archive_preparation_report.md
git add -- docs/phase3_archive_staging_manifest.md
git add -- docs/phase3_closure_report.md
git add -- docs/phase3_closure_verification_log.md
git add -- docs/phase3_formal_theorem_catalogue.md
git add -- docs/phase3_manuscript_lean_correspondence.md
git add -- docs/phase3_reconciliation_issues.md
git add -- scripts/phase3/KernelAudit.lean
git add -- scripts/phase3/verify_D5b1.py
git add -- scripts/phase3/verify_D5b2.py
git add -- scripts/phase3/verify_D5b3.py
git add -- scripts/phase3/verify_D5b4.py
git add -- scripts/phase3/verify_D5b4c.py
git add -- scripts/phase3/verify_D5b5.py
git add -- scripts/verify_phase3.sh
```

## Required later checks, after separate approval

Reconfirm branch/HEAD/index/tag objects and all approved hashes before executing any staging command. Confirm staged additions exactly equal this 2,540-path list, every index blob has its approved content, and the prospective complete index tree has exactly these 3,411 paths. Run `git diff --cached --check`; stop on any diagnostic. No committed source, manuscript, verifier or historical evidence is changed by this proposal.

The proposed commit/tag messages are in `phase3_archive_preparation_report.md`. After any later approved commit/tag, verify annotated tag target, exact committed tree/digests, final Git status and the portable cache-free audit. No post-commit result is claimed by this pre-commit manifest.

The manifest's external numeric digest must be supplied independently before approval/use. The portable proof auditor can be extracted from the marked block in `phase3_closure_verification_log.md` with no ignored file or original Git state. The original 738 signatures/1,552 records, 2,114 non-Phase-III records and 3,404 accepted input hashes must remain unchanged.
