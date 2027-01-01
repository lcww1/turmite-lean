# Four local obstructions for clockwise LRRRL squares

These Lean proofs ask how few shared visits can prevent three otherwise legal square histories from fitting together. The shortest contradiction checks just two arrivals. Both are the sixth visit at their respective sites.

| Study | What the proof checks |
|---|---|
| [Seven of eight](Seven/) | A shared contact needs eight units. Three squares supply at most seven. Dropping any of the ten individual comparisons restores compatibility in this local model. |
| [Six of seven](Six/) | Reversing the alternating crossing counts changes the useful side visits from six and eleven to five and ten. Nine comparisons suffice. |
| [Two sixth visits](Sixth/) | Each outer square forces an internal sixth arrival. The middle square cannot supply both complementary exterior arrivals. |
| [General sixth-visit theorem](GeneralSixth/) | The same two-contact obstruction holds without an upper visit limit under the stated turn phases, exterior R budgets and crossing condition. |

The general result uses the counter reduction from the [first- and fifth-visit theorem](../lrrrl-first-fifth/). The two-contact proof stands independently of the score proofs. In every case the local model permits arbitrary exterior re-entry. Each shared corner must have complementary arrival bits on the specified visits. The proofs do not assume a translation period.

The Lean projects check the local obstructions. The examples, crossing-vector enumeration and reductions from physical strip data are separate. The results leave highway existence and logarithmic growth open.

## Verification

Run `sh verify.sh` here with Lean 4.34.1 and Python 3.13, or run an individual project's script in its own folder. Each script regenerates the tables, checks them against the committed files and builds in a temporary directory. Seven also regenerates and checks the ten deletion witnesses. The projects use separate Lake environments. Each check.log records a successful run.
