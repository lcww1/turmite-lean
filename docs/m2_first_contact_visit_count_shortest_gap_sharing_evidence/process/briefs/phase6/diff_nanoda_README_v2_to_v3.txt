--- nanoda_README_v2.md
+++ nanoda_README_v3.md
@@ -5,8 +5,10 @@
 compiled module files, by the session's command). The eight steps ran as one chain, twice: a development run
 between 17:11:58 and 17:14:45 GMT on the two modules as the subagent first handed them back, and the RUN OF RECORD
 between 17:33:18 and 17:36:07 GMT on the two modules as they are committed (the subagent changed docstring text only
-between the two, in two short phases; `step_outputs/s01_to_s08_run_command.txt` holds both commands). Everything in
-this directory is of the run of record, except the one output file that is named as the development run's. Each step
+between the two, in two short phases; `step_outputs/s01_to_s08_run_command.txt` holds both commands). Everything
+that the eight-step chain produced and that is placed in this directory is of its run of record, except the one
+output file that is named as the development run's; the later checks named below, two of which read the focused
+driver's development output, are placed here too. Each step
 started after the exit of the one before it. Both chains ran while the subagent was idle, after a hand-back of its
 and before the session's next message to it (hand-backs stamped 17:09:12 and 17:32:18 GMT in the copies of its
 record; the session's next messages 17:16:46 and 17:37:28). Then: the root and source check against the focused
