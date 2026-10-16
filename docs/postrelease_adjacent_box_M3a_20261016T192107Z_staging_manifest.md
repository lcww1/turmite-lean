# Exact provisional staging manifest — 20261016T192107Z

**BLOCKED — review proposal only. Do not execute staging commands.** The cold-copy prerequisite failed. This list identifies the exact tested candidate payload, not an approved final maintenance release.

The baseline is `dbeaf12ec4b9ea21edd35af4c630466b9eb60022`. The candidate contains **3,863 files**: 3,423 unchanged v3 files, the one authorised mathematical edit and 439 additions. Total candidate size is **250,058,625 bytes**; the 439 additions occupy **139,547,447 bytes**. All pre-existing M1/M2 untracked files are retained, including failed logs and original BLOCKED statuses. No pre-existing file has been removed, renamed or rewritten.

The canonical manifest is `postrelease_adjacent_box_M3a_20261016T192107Z_evidence/staging_manifest.json`. Its exact file SHA-256 is:

`8c3e0edec6f6477b0cd2341826bc10ebef854c102e1fa67b35a549b8d5dd3807`

It contains all **440 explicitly named staging entries**, each with change class, byte count and SHA-256. The complete candidate file hashes, including every unchanged v3 file, are in `payload_proposal.json` and `cold_copy_before.json`. No self-hash is embedded in the canonical manifest; its detached digest is `staging_manifest.sha256`.

All new M3a reports/evidence are review-only outputs excluded from this blocked payload proposal. The proposed cold candidate is therefore a finite frozen tree, and the manifest does not recursively include itself. All ignored paths, Git internals and protected reference trees are excluded. The initial ignored-path inventory preserves names/hashes for review without proposing them for staging. After portability is resolved, regenerate the payload and counts; do not mechanically approve this provisional list.

| Change | Path | Bytes | SHA-256 |
| --- | --- | --- | --- |
| modify | `TurmiteLean/Phase3/GammaReturnBoxExamples.lean` | 6636 | `82eaf4af9497a598f4fd0cb63dcab319c58586e331f20737b4e132586f514eac` |
| add | `docs/postrelease_adjacent_box_M2_evidence/approved_expected_type.txt` | 933 | `40bf4b518d8ce5f491e224fad9fb4c36f5b718114279459c37711bb649f6855b` |
| add | `docs/postrelease_adjacent_box_M2_evidence/completion_status.json` | 1252 | `9e08170dd554c1d715b112f14208ecbc87dfe1a755b2e56608515b4c04c47c78` |
| add | `docs/postrelease_adjacent_box_M2_evidence/exact_source.diff` | 812 | `271a80d5dd131c9cfa5c19b76dc7e072d41fd4378ccc32ce0784dd434b3b66e0` |
| add | `docs/postrelease_adjacent_box_M2_evidence/file_hashes.json` | 523543 | `3d2edcc3e0f59377aad70ca6664546e6b1378b7bc823995369667d7722f9d85d` |
| add | `docs/postrelease_adjacent_box_M2_evidence/final_documentation_checks.json` | 943 | `181b70f75c4b9701b1318ec5a0b3cc15c89448eb91adffbd58a46d7bbbb267a6` |
| add | `docs/postrelease_adjacent_box_M2_evidence/gate_summary.json` | 6559 | `8b41b87dea15ed17bc973162a5ef508e69a02bf8c385f4557af1c3ae1193e75d` |
| add | `docs/postrelease_adjacent_box_M2_evidence/independent_contract.json` | 674 | `bc0f5af1ed0a3ea21957b3a7b0bf6161f140796d0e52a520da6e3601f75986b3` |
| add | `docs/postrelease_adjacent_box_M2_evidence/logs/001_lean_version.txt` | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` |
| add | `docs/postrelease_adjacent_box_M2_evidence/logs/002_candidate_aggregate_build.txt` | 7247 | `0518481c808f919387d0775a834db23a8c8eda00d019017aafe273bc2b080cd5` |
| add | `docs/postrelease_adjacent_box_M2_evidence/logs/003_independent_signature_and_telescope.txt` | 760 | `54dac9858ab29dd225f52c33146f0a7a6ef6f6ff5e45b98dc12c5a9a00a79e64` |
| add | `docs/postrelease_adjacent_box_M2_evidence/logs/004_physical_all_admitted_labels_and_ports.txt` | 606 | `e8d4382e1e98fd9eded2df68e7d24db790cd764c2c608c16a03f25be98dae9f5` |
| add | `docs/postrelease_adjacent_box_M2_evidence/logs/005_unknown_identifier_expected_rejection.txt` | 264 | `d8a6922a8643d95b7d4faed315cc7b505fe63444619bbf7daaa033edfe01c290` |
| add | `docs/postrelease_adjacent_box_M2_evidence/logs/006_fifty_phase3_physical_certificates.txt` | 39851 | `9db93d280135ca4796313684fbf4a5ddf02ace44562bdbcd4c8f05b6c0650b0e` |
| add | `docs/postrelease_adjacent_box_M2_evidence/logs/007_baseline_aggregate_build.txt` | 7248 | `faedcfe245c8d51528ce9db361ef885b6da6c25a417a68b6ac72e1f206f9e39b` |
| add | `docs/postrelease_adjacent_box_M2_evidence/logs/008_baseline_full_declaration_graph.txt` | 528 | `6b239c39b65f57277a22c966cf6de6359e75a8e74661889b2711ea1eeb40dc07` |
| add | `docs/postrelease_adjacent_box_M2_evidence/path_inventory.json` | 2951 | `c72a3f60d58c6fdf3af1167da8fb4c27ab6f45c0ef158d8b73ea0addc23fcd89` |
| add | `docs/postrelease_adjacent_box_M2_evidence/physical_controls.json` | 44141 | `b4a9e599a633a4776dc78b814c2698ed9533bcbbca4a5adcebb4c60878cc9c40` |
| add | `docs/postrelease_adjacent_box_M2_evidence/post_failure_preservation.json` | 2596 | `566350d5d0690f3c7e59423e9efe6bbf629c25bf01b1f8957f2fe08ce9a7e001` |
| add | `docs/postrelease_adjacent_box_M2_evidence/preflight.json` | 520372 | `dca80547d1b17702597bdf443b63934a6d70026f6acaa8dda2240ce144cd278a` |
| add | `docs/postrelease_adjacent_box_M2_evidence/report_draft_formatting_record.json` | 625 | `a71a28ca7663e2742e10b7682626e1784002038f116540f186324598f5d12f21` |
| add | `docs/postrelease_adjacent_box_M2_evidence/setup_commands.json` | 1106 | `e2216ac41034c13bbf74bbb7dd655f49c103af76c807cd6c063f8155450a9c8f` |
| add | `docs/postrelease_adjacent_box_M2_evidence/source_change.json` | 458 | `dd3ac1fed0b666e2b5d3c5815c514a8fec58e93bd0053d5d14660ff9912fba6e` |
| add | `docs/postrelease_adjacent_box_M2_evidence/unknown_identifier_fixture.lean.txt` | 927 | `9fc6999af9559c1e1e45d50563c61aba3e5aef5d0f88c6b4fe264dc835e6af6e` |
| add | `docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_comparison.md` | 9934 | `d02eb73d0880df1a74c9df2baa15c3f8676312a0e18920d58914ffc7492e03b8` |
| add | `docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/approved_expected_type.txt` | 933 | `40bf4b518d8ce5f491e224fad9fb4c36f5b718114279459c37711bb649f6855b` |
| add | `docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/checkpoint_logs/immutable_v3_cold_aggregate_build.txt` | 7248 | `2d025c400dda805cb4ed44f7c9f59ca5acf4b2234cae4fd6ae58efd08d5d73a3` |
| add | `docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/checkpoint_logs/repaired_inspector_first.txt` | 8918463 | `781a29df495d073a3a3e07a0f2a70c4344199cb7afc64f8e7e3e8e9ea9b229b0` |
| add | `docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/checkpoint_logs/repaired_inspector_second.txt` | 8918463 | `781a29df495d073a3a3e07a0f2a70c4344199cb7afc64f8e7e3e8e9ea9b229b0` |
| add | `docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/driver_assertion_failure.json` | 791 | `008c8b91fef1f0fa6d88cd1cfa33b8953be1efebbea04699302509718171c913` |
| add | `docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/driver_configuration.json` | 412 | `8654350706aaf508ac7ad5e7e8cfaf006ce81de4f465fd3eb499597ecac76112` |
| add | `docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/failed_inspector_before_exact_repair_20261016T162342Z.lean.txt` | 3947 | `36dab4d6f9313895738e12e46efc1ac8a72201fccef38b575223c23e5d0972ac` |
| add | `docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/file_hashes.json` | 14205 | `f97735b4c7af4646790eebf51f30e770a14dc239bd643e0f9c0c2161bede8456` |
| add | `docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/foundation_order_discrepancies.json` | 803535 | `ac9bb8b65040f5c6821474b27a855502106b7ac4693c4576eb460214bbda18ac` |
| add | `docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/gate_summary.json` | 6877 | `c16d43091da98cc1192c8975ce7428402b031b78feb3a57487c5ec8f93198c01` |
| add | `docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/independent_contract.json` | 674 | `bc0f5af1ed0a3ea21957b3a7b0bf6161f140796d0e52a520da6e3601f75986b3` |
| add | `docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/inspector_exact_repair.diff` | 421 | `a6af05498d4b636d66fdad0a5ef093e506ad1e2cb9fca0fb9120dd86beb85611` |
| add | `docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/inspector_exact_repair.json` | 682 | `f50317173e443e2effc87fe55d6b97e85204984b2ed62596e5d0f27ad6843ef7` |
| add | `docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/logs/001_lean_version.txt` | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` |
| add | `docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/logs/002_candidate_aggregate_build.txt` | 7248 | `5f212796311cacf8e8d8727ea642eb465ac3a7678af06f66e72678b685f374fc` |
| add | `docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/logs/003_independent_signature_and_telescope.txt` | 760 | `54dac9858ab29dd225f52c33146f0a7a6ef6f6ff5e45b98dc12c5a9a00a79e64` |
| add | `docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/logs/004_physical_all_admitted_labels_and_ports.txt` | 606 | `e8d4382e1e98fd9eded2df68e7d24db790cd764c2c608c16a03f25be98dae9f5` |
| add | `docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/logs/005_unknown_identifier_expected_rejection.txt` | 264 | `d8a6922a8643d95b7d4faed315cc7b505fe63444619bbf7daaa033edfe01c290` |
| add | `docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/logs/006_fifty_phase3_physical_certificates.txt` | 39851 | `9db93d280135ca4796313684fbf4a5ddf02ace44562bdbcd4c8f05b6c0650b0e` |
| add | `docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/logs/007_baseline_aggregate_build.txt` | 7248 | `280de50074308f01f0cf336fb783bdafa800e5c9565d93a93c92bf55b5acc313` |
| add | `docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/logs/008_baseline_full_declaration_graph.txt` | 8918463 | `781a29df495d073a3a3e07a0f2a70c4344199cb7afc64f8e7e3e8e9ea9b229b0` |
| add | `docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/logs/009_candidate_full_declaration_graph.txt` | 8918092 | `9f0f81a9d6be271ed7e013c724c2c6a8d98d4f755750b1e7c1dbacd41ade0a73` |
| add | `docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/path_inventory.json` | 15747 | `182c3085c3c02cd48c3dc4c5d31fcf86d41651c2e3dfb70e4114dc77ba9f19b7` |
| add | `docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/physical_controls.json` | 44141 | `b4a9e599a633a4776dc78b814c2698ed9533bcbbca4a5adcebb4c60878cc9c40` |
| add | `docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/post_failure_comparison_diagnosis.json` | 1034 | `b829a57d9bab4c3fb39b0a3bfd4b6ac30c794a9f6635e410b8dd642d380a71ce` |
| add | `docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/post_failure_preservation.json` | 2589 | `99f14f7e7f75c60f0b0d8720fb0402573e5a29c90b4e79b6667a79a0c1131dc1` |
| add | `docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/post_failure_theorem_delta.json` | 10386 | `3ec6b95908a6c857348321b446c1e26347188e195ca15b8a3c652633ab17dece` |
| add | `docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/preflight.json` | 531822 | `0468cce89618b8855fa024bba0bba6d058adf6200e0b1a16659cedf8edf68487` |
| add | `docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/repair_checkpoint_summary.json` | 2624 | `8b9045db1aca592424a6bfa955f28c3276ab60b16170c677aa3ab810ab8eb0eb` |
| add | `docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/run_fresh_m2.py` | 1877 | `b507f1cedecafa62f1eab34c166acd32a88d3f3df9c48ed883bf18621f781956` |
| add | `docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/run_repair_checkpoint.py` | 4106 | `435843a0c91a9d05148b61b2f9435575b902b6b745df8cf84ba2dc7f9af50428` |
| add | `docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/unknown_identifier_fixture.lean.txt` | 927 | `9fc6999af9559c1e1e45d50563c61aba3e5aef5d0f88c6b4fe264dc835e6af6e` |
| add | `docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_status.md` | 3800 | `e7027c05644af986b78d17bf820b8cef80f14987e014ecad8d816bf6adf166cd` |
| add | `docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_verifier_repair.md` | 4089 | `1e2968f602364c635ce7f67520032cc7ee4af4d7ac4fc58c0a470cf863143ef3` |
| add | `docs/postrelease_adjacent_box_M2_implementation_report.md` | 7052 | `d3f64f3be25bd2dcd22c6c4bdc12e46856bad94f722aa5bf9821883710b0165f` |
| add | `docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_M2_3_results.md` | 1540 | `785e3d4b613cd691e0717f13c7943c1437741db64e95f2f79664d516d216641e` |
| add | `docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_M2_4_verification.md` | 1778 | `8dba8aaaec385a0b354132aa668dd363d4d447ec23f005a94b3abea2456cb86a` |
| add | `docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_compatibility.md` | 5036 | `268100fe4d6f2c5642632bad22d0eddf29dd8d468f695490aa741fd9ccc7e86f` |
| add | `docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/P0_consumers.json` | 2956 | `f1bde25568613ca4d4a7c02639c644f1f68941a77b156255a356a1e76b4e1ae4` |
| add | `docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/P1_compatibility_summary.json` | 1566 | `885be265ca27ec1e6279eb89844b7e7e96fa38b6d9ed073f684e6ec381b3b090` |
| add | `docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/P1_failure_diagnosis.json` | 892 | `80e53d4226128065869c7243f88b389a7b553ec639c51692f95122a82d01ea20` |
| add | `docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/P1_harness_failure_terminal.txt` | 776 | `d89c4fb5919644d9c516bfe9531a760747008227b1db8a96a8a9d7a195bb6640` |
| add | `docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/P1_logs/baseline_cold_aggregate_build.txt` | 7247 | `d88d1d2cc2b55da2a92edab75968216e36d6adde908308137ba76accc8b4c892` |
| add | `docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/P1_logs/baseline_new_inspector.txt` | 8918487 | `c226c2d03a56f2248b0e5dc2a95e4eb619a73cd8ad2f673f3d84409ab9a9ad0d` |
| add | `docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/approved_expected_type.txt` | 933 | `40bf4b518d8ce5f491e224fad9fb4c36f5b718114279459c37711bb649f6855b` |
| add | `docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/command_manifest.json` | 3400 | `368305dfea6d2e10d3dc3153d4f6a6ae8b78ba29ae74f27d6981a94ce14b81a7` |
| add | `docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/completion_status.json` | 1319 | `7daf27c767e3a01fe45daf44b4f29142a607c7fc9efd9b1136d0bf2096859cd2` |
| add | `docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/file_hashes.json` | 5739 | `143e302d1ce766f7ffdc1efc0a61614d401cf0f8696d5f5f84aed24bc58db0f1` |
| add | `docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/final_provenance_commands.json` | 7043 | `188182067792ee0f14ed1ec689cbe4115204bd35de693b43e7a8b92f6ab64d47` |
| add | `docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/foundation_case.py` | 780 | `e5686d4ddd1507d40e7e2edf83aabde3ed761b27638d0c14582879c55c9ccbc8` |
| add | `docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/foundation_test_cases.json` | 4070 | `afb7745238b0fdc9f6354856637b2758f562469d74238de49155fe2613020264` |
| add | `docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/independent_contract.json` | 674 | `bc0f5af1ed0a3ea21957b3a7b0bf6161f140796d0e52a520da6e3601f75986b3` |
| add | `docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/inspector_before_metadata.lean.txt` | 3949 | `05640338ac107cf31bd7df94d4a1d6c102a235a6c57071d5bde30133ddacff65` |
| add | `docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/inspector_consumers.txt` | 1936 | `6bd6f3596bd08d7162f471ec871ca8ff7d39a806c2e352b70eb0a6eeee5da20b` |
| add | `docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/inspector_metadata.diff` | 171 | `0deba560b33bbc2c827c720b67bb5d40a7c5bf99a7f577c6554e236cb396292d` |
| add | `docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/inspector_metadata_change.json` | 441 | `c0ac5aa216b455339ae754d6910793572e8f1e7871fe3993b992f36cdbf0a591` |
| add | `docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/kind_field_consumers.txt` | 15927 | `28f7edf84e1abb4f01f8a3349993da8e3e9dfe6ab1f61d95f959c0d02d7313ea` |
| add | `docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/path_inventory.json` | 329561 | `22d3e8ffafa542b8cb53fcd3df500b10ff85328598de8d7656021620d9341ce5` |
| add | `docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/post_failure_preservation.json` | 2857 | `4a6db7b59190d752d178995dc2cc701739741594a68376212502930a546fff9b` |
| add | `docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/preflight.json` | 570162 | `17e84a59f2df4902cf7aab4c30f90ab5e543e74929356837644710b48a7132a5` |
| add | `docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/report_formatting.json` | 521 | `d7693c9dcddd6111879bd06661bea1049633e59d205960074da421687fc66834` |
| add | `docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/run_P1_compatibility.py` | 5296 | `6d92d9a6978f321f016eeccf4083d302b3a5b9ba374d81aa87be9f4ab724beca` |
| add | `docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/run_P2_fresh_m2.py` | 3058 | `907d962dddadd84e9a8905d18d080d502eaeb505f43d6ee49b81c0e8c0a073d8` |
| add | `docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/run_P3_full_coverage.py` | 8083 | `39a2e933769c3a99c9daf8813a48b80ac1b55bc36177e2e8c73dd61f246fb710` |
| add | `docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/run_foundation_regressions.py` | 1889 | `da91d2c69ec589d33c02741b4f3ff9dbfb707e0c874eaac88a62f06d269af51f` |
| add | `docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_final_status.md` | 5326 | `fea23a97360f1dd3215c97d4ef6e2df599b6663bf690ca96415f204c8e961b7b` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_M2_3_comparison.md` | 8313 | `65ad33acecb4f32245b55ddd79bee70da14c9dfee1f3f07befd9e35c263a8db7` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_M2_4_verification.md` | 4642 | `370e101372d4428ff5e0bcff68df5d5db11650b6c6f6328c5c388980d33267b2` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_driver_change.md` | 5211 | `486604afc4d6e1cd490b842fa951e2fe494ebca123cbad09d0a58b172afb0cb9` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/O0_logs/additional_allowed_axiom.txt` | 574 | `ff69bdd2ba8e8bbe559ef9888bce508d1af7801e802f3bf6b4083ca097253c5a` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/O0_logs/additional_fourth_axiom.txt` | 753 | `3b30dd29185669d00b0912403641aa54f2904afdcb91d4c8c774a66ca6864f44` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/O0_logs/duplicate_actual.txt` | 763 | `d880e4758d77e6b4d5dbcb3a725978e1404bfc686a398122614193c60b5cc803` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/O0_logs/duplicate_both.txt` | 764 | `dd3b0d96fa5b36137926450c1a18c9515960fe74a61b3d403e264846613502ee` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/O0_logs/duplicate_expected.txt` | 764 | `dd3b0d96fa5b36137926450c1a18c9515960fe74a61b3d403e264846613502ee` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/O0_logs/empty_memberships.txt` | 48 | `91c572ed8b9969f3c20cc9a266da0c0bc2ee4667ba91e6acc4e802b1202c52cf` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/O0_logs/extra_declaration_key.txt` | 612 | `6e96f86a872c0e6e1caaf348ebbe640c0c90e93987ce1258e8d6b0e21a70d8ab` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/O0_logs/identical_memberships.txt` | 52 | `4b95bf1dfc38f4d3fa9a9c2535e02653bb52008a5fe31be2dcd872e11c618586` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/O0_logs/incorrect_axiom_spelling.txt` | 753 | `3b30dd29185669d00b0912403641aa54f2904afdcb91d4c8c774a66ca6864f44` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/O0_logs/missing_axiom.txt` | 574 | `ff69bdd2ba8e8bbe559ef9888bce508d1af7801e802f3bf6b4083ca097253c5a` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/O0_logs/missing_declaration_key.txt` | 612 | `6e96f86a872c0e6e1caaf348ebbe640c0c90e93987ce1258e8d6b0e21a70d8ab` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/O0_logs/nonstring_axiom.txt` | 801 | `ecbbe497cd8890e3f54b84ff97cc75533f425ddcb71857ddaf008af5c2e1978a` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/O0_logs/permuted_memberships.txt` | 51 | `e225f8b08e03b39e4a0a439cd7ca17c5260998af12a574598230ce44a2a496d4` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/O0_logs/true_baseline_candidate_difference.txt` | 574 | `ff69bdd2ba8e8bbe559ef9888bce508d1af7801e802f3bf6b4083ca097253c5a` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/O0_regression_summary.json` | 10156 | `e6d035d5bcc95e6e7b344cf66b0769bf477663d07a3eae7312f901bb01778bb4` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/O1_required_dependency_barrier.json` | 294 | `b7e5dd7688a74102b1e218795819dec51aec838c2ee079e6531f0a99d9c4ea3c` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/O2_scanner_failure.json` | 1588 | `c9b6e8345ef32c95f3836283f0a319e914383e91f75243ce63cdde93ce59bfa1` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/all_801_theorem_binder_checks.json` | 1429778 | `9a72004ac3bbc9684b83ac9e10a6b60fb793824a6193c260f9c64c71c793acad` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/all_original_constant_comparisons.json` | 2850665 | `3d920933881a02282b8ebc8f80a5ad472416afce678283770c46626cc0df742b` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/approved_expected_type.txt` | 933 | `40bf4b518d8ce5f491e224fad9fb4c36f5b718114279459c37711bb649f6855b` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/archive_phase2_readonly_FAILED/aggregate_build.txt` | 40 | `4681a08273185295e24199796e9ac24ff6b51ad79e6303cff0ccd142e5477488` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/archive_phase2_readonly_FAILED/archived_build.txt` | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/archive_phase2_readonly_FAILED/lake_version.txt` | 53 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/archive_phase2_readonly_FAILED/lean_version.txt` | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/archive_phase2_readonly_FAILED/verification_summary.json` | 1788 | `b0b3f0f71e2f6b3cca9d94e679874c0720fe813f03523b6babf35f6fcfc552bf` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/command_log.json` | 40676 | `1be7b957c49ec1d66069acca9b806ff8276f3ad9c7fae6c977732f47965b1c28` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/delivery_formatting.json` | 651 | `8eb32eedbfec14cdfb0e462b276fdb8b4b223a7a360cdcef9726aac2c12f8aa7` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/driver_before_orderfix.py.txt` | 21211 | `936380a1109da510d52ad77f087c88d2198e51889f641c415ce14daa99b71963` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/exact_theorem_change.json` | 10279 | `4567a6b26eb892dfaeb27c09887d492c95d396c4b549c084f65fb23de75f1c76` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/file_hashes.json` | 18238 | `793cf38b3d4dbf7b491338c574b411033b550869930c3772d4e6d0aa78af0a27` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/final_preservation.json` | 2361 | `af076ffae74c098a3ef0236ee0ec11ad8f496010646e9cd7b39073641e97517a` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/final_status.json` | 1309 | `c5f855a0678466802a0d582add0d5601bd9e9eac49c883ecf35f4a08ea692b46` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/foundation_case.py` | 780 | `e5686d4ddd1507d40e7e2edf83aabde3ed761b27638d0c14582879c55c9ccbc8` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/foundation_orderfix.diff` | 1638 | `0714e412d0b317b93265959ea33aeebfa47f1171b63d8407f6c3a3a36df9eddd` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/foundation_orderfix.json` | 808 | `6bca2cfed6cb22fada9a660901d6d1c4a8d91c689a0d7fcd22c638b1a93d6676` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/foundation_test_cases.json` | 4070 | `afb7745238b0fdc9f6354856637b2758f562469d74238de49155fe2613020264` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/fresh_foundation_membership_results.json` | 143468 | `e97fb9dc1008e9148f265b49c524fe879aea98727e21d3b52e4b5d87c2b13641` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/gate_summary.json` | 31446 | `a94432948bcc7fa6f1e3fdf44d11b573ef08b1e60e4844bb26d685135de67dd6` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/independent_contract.json` | 674 | `bc0f5af1ed0a3ea21957b3a7b0bf6161f140796d0e52a520da6e3601f75986b3` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/001_lean_version.txt` | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/002_candidate_aggregate_build.txt` | 7248 | `8131e9797f324258e4fa009e5b4615dda99a5c0f83c1e004a6dbbd1fc9e8b906` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/003_independent_signature_and_telescope.txt` | 760 | `54dac9858ab29dd225f52c33146f0a7a6ef6f6ff5e45b98dc12c5a9a00a79e64` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/004_physical_all_admitted_labels_and_ports.txt` | 606 | `e8d4382e1e98fd9eded2df68e7d24db790cd764c2c608c16a03f25be98dae9f5` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/005_unknown_identifier_expected_rejection.txt` | 264 | `d8a6922a8643d95b7d4faed315cc7b505fe63444619bbf7daaa033edfe01c290` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/006_fifty_phase3_physical_certificates.txt` | 39851 | `9db93d280135ca4796313684fbf4a5ddf02ace44562bdbcd4c8f05b6c0650b0e` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/007_baseline_aggregate_build.txt` | 7249 | `17b41b1b082cf8a937590ef800c7c56bf09c21197aafca8deab7a6d7f3118048` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/008_baseline_full_declaration_graph.txt` | 8918463 | `781a29df495d073a3a3e07a0f2a70c4344199cb7afc64f8e7e3e8e9ea9b229b0` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/009_candidate_full_declaration_graph.txt` | 8918092 | `9f0f81a9d6be271ed7e013c724c2c6a8d98d4f755750b1e7c1dbacd41ade0a73` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/010_candidate_phase3_inventory.txt` | 670541 | `d99fc9d32c81c969693b1fc4be21be9d50fbbba0b29ca5ef29ad52bd59b254d0` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/011_noauto_CompanionHypergraph.txt` | 724 | `24033b1f1f9020a941ced4840c6df638ffd3261d44a13f470a4335f453c3e0dd` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/012_noauto_CompanionIncidence.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/013_noauto_GammaFlankingBounds.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/014_noauto_GammaFlankingExamples.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/015_noauto_GammaGrowthBinExamples.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/016_noauto_GammaGrowthBins.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/017_noauto_GammaPhysicalExamples.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/018_noauto_GammaPieces.txt` | 1089 | `28c697bac7e552d7d30a9b11773d9947939da7ae6158bb24650928f24abb3263` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/019_noauto_explicit_universes_GammaPieces.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/020_noauto_GammaReturn.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/021_noauto_GammaReturnBoundingBox.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/022_noauto_GammaReturnBoxExamples.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/023_noauto_GammaReturnExamples.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/024_noauto_GammaReturnFactorisation.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/025_noauto_GammaReturnFactorisationExamples.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/026_noauto_GammaReturnOrbitExamples.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/027_noauto_GammaReturnOrbits.txt` | 512 | `7eb20cd14b6b9ffd7230a94a99f178d1cdd3a0032c24fc475768201a9d53236b` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/028_noauto_GammaReturnSupport.txt` | 130 | `63669b092ba414f2432c640f766d3eb5729c7fa714663efbed49c422890d7387` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/029_noauto_GammaReturnSupportExamples.txt` | 544 | `5e9dd2b76c4ce89bffab7d4ef4a21a45b804a2696182becb0272c8fa7dc888c5` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/030_noauto_GammaSlotExamples.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/031_noauto_GammaSlots.txt` | 1080 | `b2f251b368bbd00958fbefe44f607f4ca5396b04a1946f321739ecfc144c55cb` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/032_noauto_explicit_universes_GammaSlots.txt` | 952 | `b13f9de875b5bb35ec928eae139179bdbe17c49fe70c20b1cb2fcde6f027ea6d` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/033_noauto_GammaStar.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/034_noauto_GammaStarExamples.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/035_noauto_InteractionBlocks.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/036_noauto_InteractionBlocksExamples.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/037_noauto_LocalIncidence.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/038_noauto_LocalIncidenceExamples.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/039_noauto_RoutingHypergraph.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/040_noauto_RoutingHypergraphExamples.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/041_candidate_default_lake_build.txt` | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/042_candidate_phase2_phase3_rebuild.txt` | 2964 | `100e00061286cd3a36c8378df335b82a17d8b46d5be5b6444134724b404bbe9f` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/043_unmodified_archive_phase2_readonly_audit.txt` | 1031 | `886e8d6519195f2f3567d7b99c54ce8fb73c99a03410f5feb82880cc08c70231` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/noauto_module_controls.json` | 3839 | `e9c593a7c34cb5470bdcd91d2284fbbebc2d4f4854064c55a025d1d5e5b88974` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/path_inventory.json` | 323441 | `5a10cd6730608480e8b9402dd8b6f5493df1b45a1eef67c0a801599beb0219a0` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/physical_controls.json` | 44141 | `b4a9e599a633a4776dc78b814c2698ed9533bcbbca4a5adcebb4c60878cc9c40` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/post_failure_preservation.json` | 2768 | `b40b54e9ca8cbef2bb4d1736e969491cf1099d963a22ab221c367fa1d9741e99` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/preflight.json` | 541478 | `bb77d04cba3c423c9f53f74efa71262ee34ec24fab897c78c93920a237706919` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/proposed_phase3_constant_inventory.json` | 768723 | `52b418d274c8bb514e2c8bc6027768d7097951ad3bb38288d1ee0a8cf4ccc45e` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/proposed_phase3_named_inventory.json` | 752725 | `f4f1b6e61d5d74a7332df044de94fe2807b0a3a4034ef71ed7ee3d9f9c864fe4` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/reviewed_implicit_proof_binders.json` | 9779 | `37ce8d4f107937703453cf7bf979fcd1da44614e78c6b8d2e85c02cb5f06f56f` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/run_O2_full_coverage.py` | 8083 | `57e400cbdf2dbc8913bacbc4722ed13054a4222f75d7513b349107a01f51eed4` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/run_foundation_regressions.py` | 1889 | `da91d2c69ec589d33c02741b4f3ff9dbfb707e0c874eaac88a62f06d269af51f` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/run_fresh_orderfix_m2.py` | 2549 | `fcd74ada5ada134d97ffa34e72ce88dcc82bc1556e539128039a2fab2004de8e` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/unknown_identifier_fixture.lean.txt` | 927 | `9fc6999af9559c1e1e45d50563c61aba3e5aef5d0f88c6b4fe264dc835e6af6e` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_final_status.md` | 5080 | `e8414669dfa03f183213ae95d9ec6378d37236facb43de0e48133ca4ed2b7edd` |
| add | `docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_regression_matrix.md` | 1854 | `d931d74f0779d8c8b428f998959eac5ba77f33bf3f81a784eefa06860643ede5` |
| add | `docs/postrelease_adjacent_box_M2_resumption_20261016T155945Z_comparison.md` | 2397 | `7850e73dc49951809ae2bd3edfa694ef171da0b419677b97cfeea434057e6341` |
| add | `docs/postrelease_adjacent_box_M2_resumption_20261016T155945Z_evidence/checkpoint_logs/immutable_v3_cold_aggregate_build.txt` | 7247 | `eef227c1d7ac8ee5bd938706387eadb28f3f5889377a40efeb14ac65ba430881` |
| add | `docs/postrelease_adjacent_box_M2_resumption_20261016T155945Z_evidence/checkpoint_logs/repaired_inspector_first.txt` | 528 | `6b239c39b65f57277a22c966cf6de6359e75a8e74661889b2711ea1eeb40dc07` |
| add | `docs/postrelease_adjacent_box_M2_resumption_20261016T155945Z_evidence/failed_inspector_20261016T155945Z.lean.txt` | 3947 | `36dab4d6f9313895738e12e46efc1ac8a72201fccef38b575223c23e5d0972ac` |
| add | `docs/postrelease_adjacent_box_M2_resumption_20261016T155945Z_evidence/file_hashes.json` | 7588 | `472624393941353a054071c1cc3c9075115939c1f82f2794249dcf070193633e` |
| add | `docs/postrelease_adjacent_box_M2_resumption_20261016T155945Z_evidence/helper_unchanged.diff` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_resumption_20261016T155945Z_evidence/inspector_repair_not_applied.json` | 998 | `a0c4181d3dbce11b970072ac95a9f880e37525f28b033d35ac486850062f361b` |
| add | `docs/postrelease_adjacent_box_M2_resumption_20261016T155945Z_evidence/path_inventory.json` | 8483 | `48ad59fb72920c15a87ec20ad7af52338ae708e1e9768d8e93f4465869a8932d` |
| add | `docs/postrelease_adjacent_box_M2_resumption_20261016T155945Z_evidence/post_failure_preservation.json` | 1368 | `cd622e589198004a1768824928027af11461c7304782ad8666cfa9d423f35a2e` |
| add | `docs/postrelease_adjacent_box_M2_resumption_20261016T155945Z_evidence/preflight.json` | 527712 | `09c69aec2e9e11106a5136233ed052679d65375c5ce8ffbca4abc0893fd36f0a` |
| add | `docs/postrelease_adjacent_box_M2_resumption_20261016T155945Z_evidence/preparation_failure.json` | 943 | `c91576d54ed2fc8b26f59240a4f1d45d054e9bbe08f215635251ef30883690f4` |
| add | `docs/postrelease_adjacent_box_M2_resumption_20261016T155945Z_evidence/repair_checkpoint_summary.json` | 2104 | `ad11765de0e47e590c9b46ad1582eec418847984e6dcf6956477366569ff2d53` |
| add | `docs/postrelease_adjacent_box_M2_resumption_20261016T155945Z_evidence/run_repair_checkpoint.py` | 4106 | `435843a0c91a9d05148b61b2f9435575b902b6b745df8cf84ba2dc7f9af50428` |
| add | `docs/postrelease_adjacent_box_M2_resumption_20261016T155945Z_status.md` | 2570 | `b3c759a1aabdb2b5a7e43a200c515d63a27799359ee37913f432233ad6258659` |
| add | `docs/postrelease_adjacent_box_M2_resumption_20261016T155945Z_verifier_repair.md` | 2300 | `7dcf0217df529a69f0618f211e8187236b8a0904120c2672e333c1ab2fdf85d4` |
| add | `docs/postrelease_adjacent_box_M2_signature_regression.md` | 6859 | `f60f2e675572fbe51bcfa9f524e89c412fb81fc8ffd61e44e682a488649d8de5` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_M2_3_results.md` | 7191 | `c9528e9d2a779c92fb800dcc89db8bda9f44feef100b55585e6c523548e6261a` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_M2_4_verification.md` | 6677 | `5715f38f7875936625c0af1c3bb8f3db6e35b32dae1cfa9b1c412f5bac8d9427` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_compatibility.md` | 5117 | `86b5f0a69575c86c54c934f6fc935e19e5aac816d99c090a6574957d82502607` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/O0_logs/additional_allowed_axiom.txt` | 570 | `07314011e829d2f93a2662db102690bdda8ea294942820e90f7d8961b09361be` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/O0_logs/additional_fourth_axiom.txt` | 749 | `de05e7d69121f73d22fa98a366d60138da47a9b71aeb73404242b3d45946e97c` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/O0_logs/duplicate_actual.txt` | 759 | `5ecdf5b932e7a7dc1d79729f77891c9c3e5cb8c84d4a134971dd61c761b95081` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/O0_logs/duplicate_both.txt` | 760 | `3c6850fa81727410223973cd3921a2fceefc4408d4f610ec135c217b2035780a` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/O0_logs/duplicate_expected.txt` | 760 | `3c6850fa81727410223973cd3921a2fceefc4408d4f610ec135c217b2035780a` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/O0_logs/empty_memberships.txt` | 48 | `91c572ed8b9969f3c20cc9a266da0c0bc2ee4667ba91e6acc4e802b1202c52cf` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/O0_logs/extra_declaration_key.txt` | 608 | `5e75d6649d0c43b579c7ce4d12d6d2723eaf88c682477bad247bb16775ea4c25` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/O0_logs/identical_memberships.txt` | 52 | `4b95bf1dfc38f4d3fa9a9c2535e02653bb52008a5fe31be2dcd872e11c618586` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/O0_logs/incorrect_axiom_spelling.txt` | 749 | `de05e7d69121f73d22fa98a366d60138da47a9b71aeb73404242b3d45946e97c` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/O0_logs/missing_axiom.txt` | 570 | `07314011e829d2f93a2662db102690bdda8ea294942820e90f7d8961b09361be` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/O0_logs/missing_declaration_key.txt` | 608 | `5e75d6649d0c43b579c7ce4d12d6d2723eaf88c682477bad247bb16775ea4c25` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/O0_logs/nonstring_axiom.txt` | 797 | `f748ad62c0b2dd4373bead8a70a5ce054c175fafa6f6758f698f76e53c1042b2` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/O0_logs/permuted_memberships.txt` | 51 | `e225f8b08e03b39e4a0a439cd7ca17c5260998af12a574598230ce44a2a496d4` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/O0_logs/true_baseline_candidate_difference.txt` | 570 | `07314011e829d2f93a2662db102690bdda8ea294942820e90f7d8961b09361be` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/O0_regression_summary.json` | 10044 | `532313825ec46d8b1c2f85565a8f4fe99a6fdfe12723a4d0d182586da0f88cb8` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P0_consumers.json` | 2956 | `f1bde25568613ca4d4a7c02639c644f1f68941a77b156255a356a1e76b4e1ae4` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P1_compatibility_summary.json` | 6665 | `758d61026c099b913ed941c2666aa419eda025933f6026a36c711d6865af4417` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P1_logs/archived_scanner_real_declaration_expected_rejection.txt` | 588 | `c57740d572ecc0242ac25f204710a3de79058e055cf4bf7a33a1e97425a06e6b` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P1_logs/archived_scanner_repaired_inspector.txt` | 21 | `6048365ee4e5b8dd7d61754797fb5801a837d64e43bfb48adf9540feb66903d7` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P1_logs/baseline_cold_aggregate_build.txt` | 7247 | `57d2b49cc2d796f2b06faf064174ec9c0047b9fbdff6998af508eb445f297bba` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P1_logs/baseline_new_inspector.txt` | 8918487 | `c226c2d03a56f2248b0e5dc2a95e4eb619a73cd8ad2f673f3d84409ab9a9ad0d` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P1_logs/baseline_old_inspector.txt` | 8918463 | `781a29df495d073a3a3e07a0f2a70c4344199cb7afc64f8e7e3e8e9ea9b229b0` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P1_logs/candidate_cold_aggregate_build.txt` | 7249 | `5c54486165c523fa398bb41743b53c43fb3cffa051433bed95b6a26f668ad26c` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P1_logs/candidate_new_inspector.txt` | 8918116 | `f3ac84c6a875b18ccee64ac7aa63bb62edabe9ad469035c63aea9e4219268257` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P1_logs/candidate_old_inspector.txt` | 8918092 | `9f0f81a9d6be271ed7e013c724c2c6a8d98d4f755750b1e7c1dbacd41ade0a73` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P2_fresh_M2_3_summary.json` | 365 | `41fa736769dc7c4d2944dc2470086e8deb3f67af5673d61e270ebbeca5a1dca1` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P2_required_dependency_barrier.json` | 422 | `cfa2e9a9ccd6375bdffec21f4d0eb513f4721841b625ec83b78b1e44f392f5a3` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_41_summary.json` | 59769 | `b2e0ad5b40e147fe9b3164d86a9b7b7e4da6f875a125e4cf3475c6b1f779b06b` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/ArchiveNames.txt` | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/Phase2AdditionalTypes.txt` | 208152 | `3673e9712dce28fc6ad586678507055e3feb2da682913ae6cd7a0472a5504da7` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/Phase2Names.txt` | 181685 | `d333e17ee4b86a785ec5a2a2a4e4673a8096b9df2cc3f735b0b079179670d029` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/Phase3AllConstantChecks.txt` | 670541 | `d99fc9d32c81c969693b1fc4be21be9d50fbbba0b29ca5ef29ad52bd59b254d0` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/Phase3StatementChecks.txt` | 529773 | `5898058b5874b8d6de1d0630874ce85b9b05f99cd1ffbd63061f384722532d2e` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/aggregate_build.txt` | 2964 | `eb6b2983f0720eaf501b9122d26e51c39e01b1662314e0dee08d13dc735ceaab` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/combined_kernel_audit.txt` | 354608 | `919622eed3b1097854739cc236fc2d11ce97efa1e9fe1054e6c9842183906cb2` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/compile_All.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/compile_CompanionHypergraph.txt` | 698 | `90f773cc39e3500d66e8c9bfa73f7c4d7975fd65d54c6ff53f584bef5565b9cf` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/compile_CompanionIncidence.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/compile_GammaFlankingBounds.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/compile_GammaFlankingExamples.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/compile_GammaGrowthBinExamples.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/compile_GammaGrowthBins.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/compile_GammaPhysicalExamples.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/compile_GammaPieces.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/compile_GammaReturn.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/compile_GammaReturnBoundingBox.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/compile_GammaReturnBoxExamples.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/compile_GammaReturnExamples.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/compile_GammaReturnFactorisation.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/compile_GammaReturnFactorisationExamples.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/compile_GammaReturnOrbitExamples.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/compile_GammaReturnOrbits.txt` | 460 | `ed650cac294fbef4772910762c70c411fc015fd8dde994a0147af600f04a2f76` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/compile_GammaReturnSupport.txt` | 117 | `175511cbf3b5ddc10a40f9328e0f82747168fea4968d9e14b13d21b04cc90abb` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/compile_GammaReturnSupportExamples.txt` | 492 | `d7cd68bd8d47744489ff42c5d53b6422ab9b86e04dec1d992b17b18987a921db` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/compile_GammaSlotExamples.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/compile_GammaSlots.txt` | 862 | `e17f3296b317cde1972b99ab354305199b06a02b70c1ccd83a24d5f6c48d8b46` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/compile_GammaStar.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/compile_GammaStarExamples.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/compile_InteractionBlocks.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/compile_InteractionBlocksExamples.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/compile_LocalIncidence.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/compile_LocalIncidenceExamples.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/compile_RoutingHypergraph.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/compile_RoutingHypergraphExamples.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/lake_version.txt` | 53 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/lean_version.txt` | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/phase2_aggregate_build.txt` | 40 | `4681a08273185295e24199796e9ac24ff6b51ad79e6303cff0ccd142e5477488` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/root_build.txt` | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_reference_preservation.json` | 1121 | `365ac05320f06f8fde69015e8095f025d939d4e0c1c20bb5358abaea85fb02bd` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/all_801_theorem_binder_checks.json` | 1429778 | `9a72004ac3bbc9684b83ac9e10a6b60fb793824a6193c260f9c64c71c793acad` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/all_original_constant_comparisons.json` | 2850665 | `3d920933881a02282b8ebc8f80a5ad472416afce678283770c46626cc0df742b` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/approved_expected_type.txt` | 933 | `40bf4b518d8ce5f491e224fad9fb4c36f5b718114279459c37711bb649f6855b` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/ArchiveStatementChecks.lean` | 39603 | `79ce3d27b3855ab980babd71c5373cc62fe16327ca8f4c10e6f08f741035f2d5` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/ArchiveStatementChecks.txt` | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/Phase2AllConstantChecks.lean` | 30533 | `359b609335b73315d8ebde8a7e78baa150c6c7f931f3462f16089fb14723ed4c` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/Phase2AllConstantChecks.txt` | 208152 | `3673e9712dce28fc6ad586678507055e3feb2da682913ae6cd7a0472a5504da7` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/Phase2StatementChecks.lean` | 25292 | `f795f515a62ab38aacf493c105b7428572d8bfb16383f04823174d036fc186cb` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/Phase2StatementChecks.txt` | 181685 | `d333e17ee4b86a785ec5a2a2a4e4673a8096b9df2cc3f735b0b079179670d029` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/aggregate_build.txt` | 40 | `4681a08273185295e24199796e9ac24ff6b51ad79e6303cff0ccd142e5477488` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/archived_build.txt` | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/archived_kernel_audit.txt` | 134964 | `efd742fc8d5eb637230020b10c97e7aaf91aa778d683381bd99aeb418eba68d5` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/archived_milestone_preservation.txt` | 80 | `247e6b0f93a9055ce9a21ee772f7ec2b783013ef105bfc2b9fb029be1ce3d610` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/archived_statement_checks.txt` | 181598 | `8bdc50e5ff6bdf93aa92bd0f4e096cdf8351bede444805822aa6c661064e6117` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/combined_kernel_audit.txt` | 191333 | `b10c561352ad35436b80a21f251c073c5eef2538344e369d4cd253ade9f390ef` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_AffectedPartition.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_AlternatingGraph.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_Basic.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_BoundingBox.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_BoundingBoxCounterexamples.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_BoundingBoxExamples.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_BoundingBoxReconstruction.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_ComponentCardinality.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_Examples.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_ExchangedArcGeometry.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_ExchangedCells.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_FiniteCardinality.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_FiniteCycles.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_GeometricExamples.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_GeometricSkeleton.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_GeometricSupport.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_JoinSplitExamples.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_JoinSplitIdentity.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_Lattice.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_LocalSurgery.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_Matching.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_OrbitCorrespondence.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_Phase2_All.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_Phase2_CurrentPermutation.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_Phase2_EntryPorts.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBox.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBoxExamples.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_Phase2_IntervalGeometry.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_Phase2_IntervalSupportReconstruction.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_Phase2_LocalSwitch.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_Phase2_LocalSwitchExamples.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_Phase2_OrbitReconstruction.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_Phase2_OrbitReconstructionExamples.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_Phase2_SegmentPermutation.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_Phase2_SwitchCompatibility.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_Phase2_SwitchFactorisation.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_ReconstructionBijection.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_ReconstructionConnectivity.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_ReconstructionExamples.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_SegmentExtraction.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_SegmentGeometry.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_SequentialRepairing.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_SurgeryComputation.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_TilingConnectivity.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_TruchetOrientation.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_TruchetTiles.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_UnaffectedComponents.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/lake_version.txt` | 53 | `36526a338068c343bedff5daa38fec328b4f722df1e8f0b5d026d4f0f908f3a3` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/lean_version.txt` | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/verification_summary.json` | 32265 | `c82c83cb5f822bd15f46b2e4b16b982cd140180de7798741a5c52733c4c95be5` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/command_manifest.json` | 142840 | `25872f0b0560bee65ec59d7e933809f9b75242c4a80f0658ab66b38e3077e25e` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/completion_status.json` | 1440 | `b21219394389922c3f1b7d7e7e96ffbd8f71bd8a151164d679a2523e9e0169ac` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/delivery_formatting.json` | 1813 | `8c01f26db3e398d8b1d6bca515ae28ccf9eaeb7746cd246ddaa0ab979472c121` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/exact_source.diff` | 812 | `271a80d5dd131c9cfa5c19b76dc7e072d41fd4378ccc32ce0784dd434b3b66e0` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/exact_theorem_change.json` | 10279 | `4567a6b26eb892dfaeb27c09887d492c95d396c4b549c084f65fb23de75f1c76` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/file_hashes.json` | 42186 | `f30c0043caa02d2d6d64a6f46435eb0c3ffc3fa6cb65aeeb4e982bc346d5d62e` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/final_preservation.json` | 3184 | `66e6a9820badff567cfdb932a0982fb1b3f02824ac13e24df153422a2dde45b7` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/final_provenance_commands.json` | 8490 | `92c18a444e1890cf34dbb985fd560d34d5469cae049806fa030e037dc14c74ed` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/foundation_case.py` | 780 | `e5686d4ddd1507d40e7e2edf83aabde3ed761b27638d0c14582879c55c9ccbc8` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/foundation_test_cases.json` | 4070 | `afb7745238b0fdc9f6354856637b2758f562469d74238de49155fe2613020264` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/fresh_foundation_memberships.json` | 143360 | `f5deed18665565622fb37be143cd9f5074640cdfff19ee0a670896d3506cbe5b` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/gate_summary.json` | 31068 | `abf6dc772b94fe827f46b2aa89f0af907bdc2f9ffb836d365fc57ed45a14b234` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/harness_utf8.diff` | 133 | `ada4d8489a970f29dd551b216faa6786cd2dbe09439b03f33e7d137a83196a26` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/harness_utf8_change.json` | 689 | `782630d144dc029bca3df8de80f915080c73e4444c83402a2ccf4afbe04117ca` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/independent_contract.json` | 674 | `bc0f5af1ed0a3ea21957b3a7b0bf6161f140796d0e52a520da6e3601f75986b3` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/inspector_before_metadata.lean.txt` | 3949 | `05640338ac107cf31bd7df94d4a1d6c102a235a6c57071d5bde30133ddacff65` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/inspector_metadata.diff` | 171 | `0deba560b33bbc2c827c720b67bb5d40a7c5bf99a7f577c6554e236cb396292d` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/inspector_metadata_change.json` | 441 | `c0ac5aa216b455339ae754d6910793572e8f1e7871fe3993b992f36cdbf0a591` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/interface_case.py` | 2134 | `22db6614319cd65589264eb2d87e63e66387683c409c44b1bb0479f83d97a996` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/interface_cases/corrected_utf8_roundtrip/helper_record.json` | 784 | `bc1b0585f435ec65a03cf4c87e061c2528056305a4727ec21b29db7ebe505c98` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/interface_cases/corrected_utf8_roundtrip/interface_child.txt` | 112 | `be6ffd187b8256ccbf452bdf1d93d8f368627a1525c0161382e372de9180774b` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/interface_cases/invalid_utf8_expected_rejection/helper_record.json` | 665 | `2a895bc0a68ea30441bd2b071a09ac8ee34d459c67a1ac7d9eacc7ee75338e86` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/interface_cases/invalid_utf8_expected_rejection/interface_child.txt` | 2 | `e4688624e5f1ad0629505e6768e3bb36244f2f3e33e751215afa820334a76ed3` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/interface_cases/old_expected_type_error/helper_record.json` | 783 | `1658a72be4b81cf323d71a9b1e2261388656a149850c1d496f93584e1d91ee71` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/interface_cases/old_expected_type_error/interface_child.txt` | 112 | `be6ffd187b8256ccbf452bdf1d93d8f368627a1525c0161382e372de9180774b` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/interface_logs/corrected_utf8_roundtrip.txt` | 100 | `50fc4b822b61b6c3cbb54cca2b8a8b81e3254c3b584794717e92697280b29d38` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/interface_logs/invalid_utf8_expected_rejection.txt` | 556 | `6769f3dc0dd47e7e549dfd3abfb53883dbad9449e9bbc3a3040f1d185f8996b0` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/interface_logs/old_expected_type_error.txt` | 652 | `fa484e200619741efb8a7ac605d72cd7092818dfebf4b255fdaa3ede8d09032b` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/interface_summary.json` | 2421 | `2c47a50cf940ea6e9d897deb0cb071c18649e89886d6dd7d912ae216dc04dd39` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/001_lean_version.txt` | 106 | `20f42f897511ec814f7616bd9a193ae7504aa2f52fb05299eb752936eb77ca6e` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/002_candidate_aggregate_build.txt` | 7247 | `ee9619bcd4725ad14a92d6e7735d6d51e8cb97cc9d9c121099bb9b6abf11ba08` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/003_independent_signature_and_telescope.txt` | 760 | `54dac9858ab29dd225f52c33146f0a7a6ef6f6ff5e45b98dc12c5a9a00a79e64` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/004_physical_all_admitted_labels_and_ports.txt` | 606 | `e8d4382e1e98fd9eded2df68e7d24db790cd764c2c608c16a03f25be98dae9f5` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/005_unknown_identifier_expected_rejection.txt` | 264 | `d8a6922a8643d95b7d4faed315cc7b505fe63444619bbf7daaa033edfe01c290` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/006_fifty_phase3_physical_certificates.txt` | 39851 | `9db93d280135ca4796313684fbf4a5ddf02ace44562bdbcd4c8f05b6c0650b0e` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/007_baseline_aggregate_build.txt` | 7248 | `55c1fb224c1151a69b29947e89b3ec7fc2539185dcba7311f3cd0443d3ba013e` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/008_baseline_full_declaration_graph.txt` | 8918487 | `c226c2d03a56f2248b0e5dc2a95e4eb619a73cd8ad2f673f3d84409ab9a9ad0d` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/009_candidate_full_declaration_graph.txt` | 8918116 | `f3ac84c6a875b18ccee64ac7aa63bb62edabe9ad469035c63aea9e4219268257` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/010_candidate_phase3_inventory.txt` | 670541 | `d99fc9d32c81c969693b1fc4be21be9d50fbbba0b29ca5ef29ad52bd59b254d0` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/011_noauto_CompanionHypergraph.txt` | 724 | `24033b1f1f9020a941ced4840c6df638ffd3261d44a13f470a4335f453c3e0dd` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/012_noauto_CompanionIncidence.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/013_noauto_GammaFlankingBounds.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/014_noauto_GammaFlankingExamples.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/015_noauto_GammaGrowthBinExamples.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/016_noauto_GammaGrowthBins.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/017_noauto_GammaPhysicalExamples.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/018_noauto_GammaPieces.txt` | 1089 | `28c697bac7e552d7d30a9b11773d9947939da7ae6158bb24650928f24abb3263` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/019_noauto_explicit_universes_GammaPieces.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/020_noauto_GammaReturn.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/021_noauto_GammaReturnBoundingBox.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/022_noauto_GammaReturnBoxExamples.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/023_noauto_GammaReturnExamples.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/024_noauto_GammaReturnFactorisation.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/025_noauto_GammaReturnFactorisationExamples.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/026_noauto_GammaReturnOrbitExamples.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/027_noauto_GammaReturnOrbits.txt` | 512 | `7eb20cd14b6b9ffd7230a94a99f178d1cdd3a0032c24fc475768201a9d53236b` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/028_noauto_GammaReturnSupport.txt` | 130 | `63669b092ba414f2432c640f766d3eb5729c7fa714663efbed49c422890d7387` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/029_noauto_GammaReturnSupportExamples.txt` | 544 | `5e9dd2b76c4ce89bffab7d4ef4a21a45b804a2696182becb0272c8fa7dc888c5` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/030_noauto_GammaSlotExamples.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/031_noauto_GammaSlots.txt` | 1080 | `b2f251b368bbd00958fbefe44f607f4ca5396b04a1946f321739ecfc144c55cb` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/032_noauto_explicit_universes_GammaSlots.txt` | 952 | `b13f9de875b5bb35ec928eae139179bdbe17c49fe70c20b1cb2fcde6f027ea6d` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/033_noauto_GammaStar.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/034_noauto_GammaStarExamples.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/035_noauto_InteractionBlocks.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/036_noauto_InteractionBlocksExamples.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/037_noauto_LocalIncidence.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/038_noauto_LocalIncidenceExamples.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/039_noauto_RoutingHypergraph.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/040_noauto_RoutingHypergraphExamples.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/041_candidate_default_lake_build.txt` | 40 | `29dcd3fd407dfea5b8f393d7b1a6c18a9c165033f82f2476641218ab83effb6f` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/042_candidate_phase2_phase3_rebuild.txt` | 2964 | `100e00061286cd3a36c8378df335b82a17d8b46d5be5b6444134724b404bbe9f` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/043_unmodified_archive_phase2_readonly_audit.txt` | 2259 | `f92918f6f5fbb7454ce27a22ffdeb4c648738c4e7da0b17c06ca53ad5dad1409` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/044_working_tree_whitespace.txt` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/noauto_module_controls.json` | 3839 | `e9c593a7c34cb5470bdcd91d2284fbbebc2d4f4854064c55a025d1d5e5b88974` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/path_inventory.json` | 381818 | `38076e5d19e0aec2f0abe925d3f3b4106bc870eb2332966ada3421a162ebb2d4` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/physical_controls.json` | 44141 | `b4a9e599a633a4776dc78b814c2698ed9533bcbbca4a5adcebb4c60878cc9c40` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/preflight.json` | 578412 | `02e645d5ed1ce3c2c14a1e288ac634a323e3e3cd627a64690942d2bc767b3bef` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/proposed_phase3_constant_inventory.json` | 768723 | `52b418d274c8bb514e2c8bc6027768d7097951ad3bb38288d1ee0a8cf4ccc45e` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/proposed_phase3_named_inventory.json` | 752725 | `f4f1b6e61d5d74a7332df044de94fe2807b0a3a4034ef71ed7ee3d9f9c864fe4` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/reviewed_implicit_proof_binders.json` | 9779 | `37ce8d4f107937703453cf7bf979fcd1da44614e78c6b8d2e85c02cb5f06f56f` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/run_P1_compatibility.py` | 5312 | `7098e389305acb28412d450be2134092366360cd824dc1599ab9497c65b5207a` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/run_P2_fresh_m2.py` | 3058 | `907d962dddadd84e9a8905d18d080d502eaeb505f43d6ee49b81c0e8c0a073d8` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/run_P3_full_coverage.py` | 8083 | `39a2e933769c3a99c9daf8813a48b80ac1b55bc36177e2e8c73dd61f246fb710` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/run_foundation_regressions.py` | 1889 | `da91d2c69ec589d33c02741b4f3ff9dbfb707e0c874eaac88a62f06d269af51f` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/run_interface_tests.py` | 1725 | `08cf6d4ae5a5fee85c307b71df4778031b16a4d93bc256b1de2bceac7a44be57` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/targeted_archived_scan.py` | 369 | `a8fc1209d061307d4e70b3c1e4b7009e2c3213b61cd0d6b7011b9a5225ce5084` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/unknown_identifier_fixture.lean.txt` | 927 | `9fc6999af9559c1e1e45d50563c61aba3e5aef5d0f88c6b4fe264dc835e6af6e` |
| add | `docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_final_status.md` | 7051 | `b084a2aed6b15f17ad5f14a79bcc2c3eb134d3c3a822633a8458f124dd1384ed` |
| add | `docs/postrelease_adjacent_box_M2_verification_report.md` | 8323 | `4ebfebc14ccdd7c06fd276239769ddb95e8fab19ec09af7bb5db7d85af4dfb79` |
| add | `docs/postrelease_adjacent_box_defect.md` | 16851 | `4456ba00605c4ce6dadde10bb1d5b47f9a72c7a2ebb666cff37ff6948242a48d` |
| add | `docs/postrelease_adjacent_box_remediation_plan.md` | 9629 | `67e23864bceff5bb6965a7645b77a07c4ebf31587bdccd6175df6deec41acb77` |
| add | `docs/postrelease_autoimplicit_audit.md` | 11639 | `4c532be270d5be731f6946b7131ae8066c7899527b739d2a1b6188e736a29488` |
| add | `scripts/maintenance/AdjacentBoxPhysical.lean` | 2551 | `c66054f0536f732d763f7c3eaf0a0becd1577902e69182591d8ae1e0607bc03a` |
| add | `scripts/maintenance/AdjacentBoxSignature.lean` | 4070 | `0eba4af0590c657bdee8287762898fcb0544245faa4aefc0122a84ad7573f273` |
| add | `scripts/maintenance/InspectAdjacentBoxRelease.lean` | 3957 | `3d2764d40986f1c3190a4f78fb7968d933d827bf7596269269ec275700557e11` |
| add | `scripts/maintenance/verify_adjacent_box_M2.py` | 22293 | `6783e206d14979df1ec7a9884137f2593adea8ab6453416f665bd53c58a83b0b` |

## Proposed future commands — not executed

These commands are a review aid only. They enumerate every proposed path individually and must not be used while M3a is BLOCKED. They require a later explicit M3b approval and a regenerated ready manifest. No wildcard, directory-wide or broad staging command is proposed.

```sh
git add -- TurmiteLean/Phase3/GammaReturnBoxExamples.lean
git add -- docs/postrelease_adjacent_box_M2_evidence/approved_expected_type.txt
git add -- docs/postrelease_adjacent_box_M2_evidence/completion_status.json
git add -- docs/postrelease_adjacent_box_M2_evidence/exact_source.diff
git add -- docs/postrelease_adjacent_box_M2_evidence/file_hashes.json
git add -- docs/postrelease_adjacent_box_M2_evidence/final_documentation_checks.json
git add -- docs/postrelease_adjacent_box_M2_evidence/gate_summary.json
git add -- docs/postrelease_adjacent_box_M2_evidence/independent_contract.json
git add -- docs/postrelease_adjacent_box_M2_evidence/logs/001_lean_version.txt
git add -- docs/postrelease_adjacent_box_M2_evidence/logs/002_candidate_aggregate_build.txt
git add -- docs/postrelease_adjacent_box_M2_evidence/logs/003_independent_signature_and_telescope.txt
git add -- docs/postrelease_adjacent_box_M2_evidence/logs/004_physical_all_admitted_labels_and_ports.txt
git add -- docs/postrelease_adjacent_box_M2_evidence/logs/005_unknown_identifier_expected_rejection.txt
git add -- docs/postrelease_adjacent_box_M2_evidence/logs/006_fifty_phase3_physical_certificates.txt
git add -- docs/postrelease_adjacent_box_M2_evidence/logs/007_baseline_aggregate_build.txt
git add -- docs/postrelease_adjacent_box_M2_evidence/logs/008_baseline_full_declaration_graph.txt
git add -- docs/postrelease_adjacent_box_M2_evidence/path_inventory.json
git add -- docs/postrelease_adjacent_box_M2_evidence/physical_controls.json
git add -- docs/postrelease_adjacent_box_M2_evidence/post_failure_preservation.json
git add -- docs/postrelease_adjacent_box_M2_evidence/preflight.json
git add -- docs/postrelease_adjacent_box_M2_evidence/report_draft_formatting_record.json
git add -- docs/postrelease_adjacent_box_M2_evidence/setup_commands.json
git add -- docs/postrelease_adjacent_box_M2_evidence/source_change.json
git add -- docs/postrelease_adjacent_box_M2_evidence/unknown_identifier_fixture.lean.txt
git add -- docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_comparison.md
git add -- docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/approved_expected_type.txt
git add -- docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/checkpoint_logs/immutable_v3_cold_aggregate_build.txt
git add -- docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/checkpoint_logs/repaired_inspector_first.txt
git add -- docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/checkpoint_logs/repaired_inspector_second.txt
git add -- docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/driver_assertion_failure.json
git add -- docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/driver_configuration.json
git add -- docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/failed_inspector_before_exact_repair_20261016T162342Z.lean.txt
git add -- docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/file_hashes.json
git add -- docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/foundation_order_discrepancies.json
git add -- docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/gate_summary.json
git add -- docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/independent_contract.json
git add -- docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/inspector_exact_repair.diff
git add -- docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/inspector_exact_repair.json
git add -- docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/logs/001_lean_version.txt
git add -- docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/logs/002_candidate_aggregate_build.txt
git add -- docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/logs/003_independent_signature_and_telescope.txt
git add -- docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/logs/004_physical_all_admitted_labels_and_ports.txt
git add -- docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/logs/005_unknown_identifier_expected_rejection.txt
git add -- docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/logs/006_fifty_phase3_physical_certificates.txt
git add -- docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/logs/007_baseline_aggregate_build.txt
git add -- docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/logs/008_baseline_full_declaration_graph.txt
git add -- docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/logs/009_candidate_full_declaration_graph.txt
git add -- docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/path_inventory.json
git add -- docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/physical_controls.json
git add -- docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/post_failure_comparison_diagnosis.json
git add -- docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/post_failure_preservation.json
git add -- docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/post_failure_theorem_delta.json
git add -- docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/preflight.json
git add -- docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/repair_checkpoint_summary.json
git add -- docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/run_fresh_m2.py
git add -- docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/run_repair_checkpoint.py
git add -- docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_evidence/unknown_identifier_fixture.lean.txt
git add -- docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_status.md
git add -- docs/postrelease_adjacent_box_M2_exact_20261016T162342Z_verifier_repair.md
git add -- docs/postrelease_adjacent_box_M2_implementation_report.md
git add -- docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_M2_3_results.md
git add -- docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_M2_4_verification.md
git add -- docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_compatibility.md
git add -- docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/P0_consumers.json
git add -- docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/P1_compatibility_summary.json
git add -- docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/P1_failure_diagnosis.json
git add -- docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/P1_harness_failure_terminal.txt
git add -- docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/P1_logs/baseline_cold_aggregate_build.txt
git add -- docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/P1_logs/baseline_new_inspector.txt
git add -- docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/approved_expected_type.txt
git add -- docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/command_manifest.json
git add -- docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/completion_status.json
git add -- docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/file_hashes.json
git add -- docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/final_provenance_commands.json
git add -- docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/foundation_case.py
git add -- docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/foundation_test_cases.json
git add -- docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/independent_contract.json
git add -- docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/inspector_before_metadata.lean.txt
git add -- docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/inspector_consumers.txt
git add -- docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/inspector_metadata.diff
git add -- docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/inspector_metadata_change.json
git add -- docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/kind_field_consumers.txt
git add -- docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/path_inventory.json
git add -- docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/post_failure_preservation.json
git add -- docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/preflight.json
git add -- docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/report_formatting.json
git add -- docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/run_P1_compatibility.py
git add -- docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/run_P2_fresh_m2.py
git add -- docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/run_P3_full_coverage.py
git add -- docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_evidence/run_foundation_regressions.py
git add -- docs/postrelease_adjacent_box_M2_metadata_20261016T170846Z_final_status.md
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_M2_3_comparison.md
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_M2_4_verification.md
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_driver_change.md
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/O0_logs/additional_allowed_axiom.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/O0_logs/additional_fourth_axiom.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/O0_logs/duplicate_actual.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/O0_logs/duplicate_both.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/O0_logs/duplicate_expected.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/O0_logs/empty_memberships.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/O0_logs/extra_declaration_key.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/O0_logs/identical_memberships.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/O0_logs/incorrect_axiom_spelling.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/O0_logs/missing_axiom.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/O0_logs/missing_declaration_key.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/O0_logs/nonstring_axiom.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/O0_logs/permuted_memberships.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/O0_logs/true_baseline_candidate_difference.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/O0_regression_summary.json
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/O1_required_dependency_barrier.json
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/O2_scanner_failure.json
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/all_801_theorem_binder_checks.json
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/all_original_constant_comparisons.json
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/approved_expected_type.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/archive_phase2_readonly_FAILED/aggregate_build.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/archive_phase2_readonly_FAILED/archived_build.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/archive_phase2_readonly_FAILED/lake_version.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/archive_phase2_readonly_FAILED/lean_version.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/archive_phase2_readonly_FAILED/verification_summary.json
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/command_log.json
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/delivery_formatting.json
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/driver_before_orderfix.py.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/exact_theorem_change.json
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/file_hashes.json
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/final_preservation.json
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/final_status.json
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/foundation_case.py
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/foundation_orderfix.diff
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/foundation_orderfix.json
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/foundation_test_cases.json
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/fresh_foundation_membership_results.json
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/gate_summary.json
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/independent_contract.json
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/001_lean_version.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/002_candidate_aggregate_build.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/003_independent_signature_and_telescope.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/004_physical_all_admitted_labels_and_ports.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/005_unknown_identifier_expected_rejection.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/006_fifty_phase3_physical_certificates.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/007_baseline_aggregate_build.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/008_baseline_full_declaration_graph.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/009_candidate_full_declaration_graph.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/010_candidate_phase3_inventory.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/011_noauto_CompanionHypergraph.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/012_noauto_CompanionIncidence.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/013_noauto_GammaFlankingBounds.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/014_noauto_GammaFlankingExamples.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/015_noauto_GammaGrowthBinExamples.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/016_noauto_GammaGrowthBins.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/017_noauto_GammaPhysicalExamples.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/018_noauto_GammaPieces.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/019_noauto_explicit_universes_GammaPieces.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/020_noauto_GammaReturn.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/021_noauto_GammaReturnBoundingBox.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/022_noauto_GammaReturnBoxExamples.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/023_noauto_GammaReturnExamples.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/024_noauto_GammaReturnFactorisation.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/025_noauto_GammaReturnFactorisationExamples.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/026_noauto_GammaReturnOrbitExamples.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/027_noauto_GammaReturnOrbits.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/028_noauto_GammaReturnSupport.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/029_noauto_GammaReturnSupportExamples.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/030_noauto_GammaSlotExamples.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/031_noauto_GammaSlots.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/032_noauto_explicit_universes_GammaSlots.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/033_noauto_GammaStar.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/034_noauto_GammaStarExamples.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/035_noauto_InteractionBlocks.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/036_noauto_InteractionBlocksExamples.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/037_noauto_LocalIncidence.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/038_noauto_LocalIncidenceExamples.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/039_noauto_RoutingHypergraph.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/040_noauto_RoutingHypergraphExamples.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/041_candidate_default_lake_build.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/042_candidate_phase2_phase3_rebuild.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/logs/043_unmodified_archive_phase2_readonly_audit.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/noauto_module_controls.json
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/path_inventory.json
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/physical_controls.json
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/post_failure_preservation.json
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/preflight.json
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/proposed_phase3_constant_inventory.json
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/proposed_phase3_named_inventory.json
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/reviewed_implicit_proof_binders.json
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/run_O2_full_coverage.py
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/run_foundation_regressions.py
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/run_fresh_orderfix_m2.py
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/unknown_identifier_fixture.lean.txt
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_final_status.md
git add -- docs/postrelease_adjacent_box_M2_orderfix_20261016T164831Z_regression_matrix.md
git add -- docs/postrelease_adjacent_box_M2_resumption_20261016T155945Z_comparison.md
git add -- docs/postrelease_adjacent_box_M2_resumption_20261016T155945Z_evidence/checkpoint_logs/immutable_v3_cold_aggregate_build.txt
git add -- docs/postrelease_adjacent_box_M2_resumption_20261016T155945Z_evidence/checkpoint_logs/repaired_inspector_first.txt
git add -- docs/postrelease_adjacent_box_M2_resumption_20261016T155945Z_evidence/failed_inspector_20261016T155945Z.lean.txt
git add -- docs/postrelease_adjacent_box_M2_resumption_20261016T155945Z_evidence/file_hashes.json
git add -- docs/postrelease_adjacent_box_M2_resumption_20261016T155945Z_evidence/helper_unchanged.diff
git add -- docs/postrelease_adjacent_box_M2_resumption_20261016T155945Z_evidence/inspector_repair_not_applied.json
git add -- docs/postrelease_adjacent_box_M2_resumption_20261016T155945Z_evidence/path_inventory.json
git add -- docs/postrelease_adjacent_box_M2_resumption_20261016T155945Z_evidence/post_failure_preservation.json
git add -- docs/postrelease_adjacent_box_M2_resumption_20261016T155945Z_evidence/preflight.json
git add -- docs/postrelease_adjacent_box_M2_resumption_20261016T155945Z_evidence/preparation_failure.json
git add -- docs/postrelease_adjacent_box_M2_resumption_20261016T155945Z_evidence/repair_checkpoint_summary.json
git add -- docs/postrelease_adjacent_box_M2_resumption_20261016T155945Z_evidence/run_repair_checkpoint.py
git add -- docs/postrelease_adjacent_box_M2_resumption_20261016T155945Z_status.md
git add -- docs/postrelease_adjacent_box_M2_resumption_20261016T155945Z_verifier_repair.md
git add -- docs/postrelease_adjacent_box_M2_signature_regression.md
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_M2_3_results.md
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_M2_4_verification.md
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_compatibility.md
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/O0_logs/additional_allowed_axiom.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/O0_logs/additional_fourth_axiom.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/O0_logs/duplicate_actual.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/O0_logs/duplicate_both.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/O0_logs/duplicate_expected.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/O0_logs/empty_memberships.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/O0_logs/extra_declaration_key.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/O0_logs/identical_memberships.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/O0_logs/incorrect_axiom_spelling.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/O0_logs/missing_axiom.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/O0_logs/missing_declaration_key.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/O0_logs/nonstring_axiom.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/O0_logs/permuted_memberships.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/O0_logs/true_baseline_candidate_difference.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/O0_regression_summary.json
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P0_consumers.json
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P1_compatibility_summary.json
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P1_logs/archived_scanner_real_declaration_expected_rejection.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P1_logs/archived_scanner_repaired_inspector.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P1_logs/baseline_cold_aggregate_build.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P1_logs/baseline_new_inspector.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P1_logs/baseline_old_inspector.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P1_logs/candidate_cold_aggregate_build.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P1_logs/candidate_new_inspector.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P1_logs/candidate_old_inspector.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P2_fresh_M2_3_summary.json
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P2_required_dependency_barrier.json
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_41_summary.json
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/ArchiveNames.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/Phase2AdditionalTypes.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/Phase2Names.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/Phase3AllConstantChecks.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/Phase3StatementChecks.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/aggregate_build.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/combined_kernel_audit.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/compile_All.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/compile_CompanionHypergraph.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/compile_CompanionIncidence.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/compile_GammaFlankingBounds.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/compile_GammaFlankingExamples.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/compile_GammaGrowthBinExamples.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/compile_GammaGrowthBins.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/compile_GammaPhysicalExamples.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/compile_GammaPieces.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/compile_GammaReturn.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/compile_GammaReturnBoundingBox.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/compile_GammaReturnBoxExamples.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/compile_GammaReturnExamples.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/compile_GammaReturnFactorisation.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/compile_GammaReturnFactorisationExamples.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/compile_GammaReturnOrbitExamples.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/compile_GammaReturnOrbits.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/compile_GammaReturnSupport.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/compile_GammaReturnSupportExamples.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/compile_GammaSlotExamples.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/compile_GammaSlots.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/compile_GammaStar.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/compile_GammaStarExamples.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/compile_InteractionBlocks.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/compile_InteractionBlocksExamples.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/compile_LocalIncidence.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/compile_LocalIncidenceExamples.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/compile_RoutingHypergraph.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/compile_RoutingHypergraphExamples.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/lake_version.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/lean_version.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/phase2_aggregate_build.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_full_logs/root_build.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/P3_reference_preservation.json
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/all_801_theorem_binder_checks.json
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/all_original_constant_comparisons.json
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/approved_expected_type.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/ArchiveStatementChecks.lean
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/ArchiveStatementChecks.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/Phase2AllConstantChecks.lean
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/Phase2AllConstantChecks.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/Phase2StatementChecks.lean
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/Phase2StatementChecks.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/aggregate_build.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/archived_build.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/archived_kernel_audit.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/archived_milestone_preservation.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/archived_statement_checks.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/combined_kernel_audit.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_AffectedPartition.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_AlternatingGraph.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_Basic.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_BoundingBox.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_BoundingBoxCounterexamples.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_BoundingBoxExamples.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_BoundingBoxReconstruction.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_ComponentCardinality.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_Examples.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_ExchangedArcGeometry.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_ExchangedCells.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_FiniteCardinality.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_FiniteCycles.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_GeometricExamples.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_GeometricSkeleton.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_GeometricSupport.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_JoinSplitExamples.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_JoinSplitIdentity.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_Lattice.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_LocalSurgery.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_Matching.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_OrbitCorrespondence.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_Phase2_All.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_Phase2_CurrentPermutation.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_Phase2_EntryPorts.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBox.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_Phase2_IntervalBoundingBoxExamples.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_Phase2_IntervalGeometry.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_Phase2_IntervalSupportReconstruction.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_Phase2_LocalSwitch.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_Phase2_LocalSwitchExamples.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_Phase2_OrbitReconstruction.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_Phase2_OrbitReconstructionExamples.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_Phase2_SegmentPermutation.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_Phase2_SwitchCompatibility.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_Phase2_SwitchFactorisation.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_ReconstructionBijection.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_ReconstructionConnectivity.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_ReconstructionExamples.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_SegmentExtraction.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_SegmentGeometry.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_SequentialRepairing.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_SurgeryComputation.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_TilingConnectivity.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_TruchetOrientation.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_TruchetTiles.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/compile_TurmiteLean_UnaffectedComponents.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/lake_version.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/lean_version.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/archive_phase2_readonly/verification_summary.json
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/command_manifest.json
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/completion_status.json
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/delivery_formatting.json
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/exact_source.diff
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/exact_theorem_change.json
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/file_hashes.json
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/final_preservation.json
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/final_provenance_commands.json
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/foundation_case.py
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/foundation_test_cases.json
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/fresh_foundation_memberships.json
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/gate_summary.json
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/harness_utf8.diff
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/harness_utf8_change.json
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/independent_contract.json
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/inspector_before_metadata.lean.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/inspector_metadata.diff
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/inspector_metadata_change.json
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/interface_case.py
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/interface_cases/corrected_utf8_roundtrip/helper_record.json
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/interface_cases/corrected_utf8_roundtrip/interface_child.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/interface_cases/invalid_utf8_expected_rejection/helper_record.json
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/interface_cases/invalid_utf8_expected_rejection/interface_child.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/interface_cases/old_expected_type_error/helper_record.json
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/interface_cases/old_expected_type_error/interface_child.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/interface_logs/corrected_utf8_roundtrip.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/interface_logs/invalid_utf8_expected_rejection.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/interface_logs/old_expected_type_error.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/interface_summary.json
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/001_lean_version.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/002_candidate_aggregate_build.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/003_independent_signature_and_telescope.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/004_physical_all_admitted_labels_and_ports.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/005_unknown_identifier_expected_rejection.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/006_fifty_phase3_physical_certificates.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/007_baseline_aggregate_build.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/008_baseline_full_declaration_graph.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/009_candidate_full_declaration_graph.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/010_candidate_phase3_inventory.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/011_noauto_CompanionHypergraph.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/012_noauto_CompanionIncidence.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/013_noauto_GammaFlankingBounds.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/014_noauto_GammaFlankingExamples.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/015_noauto_GammaGrowthBinExamples.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/016_noauto_GammaGrowthBins.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/017_noauto_GammaPhysicalExamples.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/018_noauto_GammaPieces.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/019_noauto_explicit_universes_GammaPieces.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/020_noauto_GammaReturn.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/021_noauto_GammaReturnBoundingBox.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/022_noauto_GammaReturnBoxExamples.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/023_noauto_GammaReturnExamples.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/024_noauto_GammaReturnFactorisation.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/025_noauto_GammaReturnFactorisationExamples.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/026_noauto_GammaReturnOrbitExamples.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/027_noauto_GammaReturnOrbits.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/028_noauto_GammaReturnSupport.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/029_noauto_GammaReturnSupportExamples.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/030_noauto_GammaSlotExamples.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/031_noauto_GammaSlots.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/032_noauto_explicit_universes_GammaSlots.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/033_noauto_GammaStar.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/034_noauto_GammaStarExamples.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/035_noauto_InteractionBlocks.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/036_noauto_InteractionBlocksExamples.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/037_noauto_LocalIncidence.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/038_noauto_LocalIncidenceExamples.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/039_noauto_RoutingHypergraph.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/040_noauto_RoutingHypergraphExamples.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/041_candidate_default_lake_build.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/042_candidate_phase2_phase3_rebuild.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/043_unmodified_archive_phase2_readonly_audit.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/logs/044_working_tree_whitespace.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/noauto_module_controls.json
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/path_inventory.json
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/physical_controls.json
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/preflight.json
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/proposed_phase3_constant_inventory.json
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/proposed_phase3_named_inventory.json
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/reviewed_implicit_proof_binders.json
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/run_P1_compatibility.py
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/run_P2_fresh_m2.py
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/run_P3_full_coverage.py
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/run_foundation_regressions.py
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/run_interface_tests.py
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/targeted_archived_scan.py
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_evidence/unknown_identifier_fixture.lean.txt
git add -- docs/postrelease_adjacent_box_M2_utf8_20261016T172349Z_final_status.md
git add -- docs/postrelease_adjacent_box_M2_verification_report.md
git add -- docs/postrelease_adjacent_box_defect.md
git add -- docs/postrelease_adjacent_box_remediation_plan.md
git add -- docs/postrelease_autoimplicit_audit.md
git add -- scripts/maintenance/AdjacentBoxPhysical.lean
git add -- scripts/maintenance/AdjacentBoxSignature.lean
git add -- scripts/maintenance/InspectAdjacentBoxRelease.lean
git add -- scripts/maintenance/verify_adjacent_box_M2.py
```
