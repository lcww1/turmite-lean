# Two three-square obstructions for LRRRL

How little of a shared corner’s history can already force a contradiction? These two results concern different triples of clockwise squares. Each square must have one complete history that works at all four corners. Neighbours must give complementary internal arrival bits at the specified contacts.

| Proof | Information used | Contradiction |
|---|---|---|
| [Through visit six](Lean/) · `Six.sixVisits` | Three contacts, ignoring all visits after six | Matching the two side contacts leaves at most 3 + 2 units at a contact requiring 6. |
| [Three individual visits](Trio/) · `Trio.impossible` | One fifth visit and two first visits | The three squares together contribute exactly two internal arrivals. The three contacts require three. |

Each note specifies the corner numbering, visit counts, edge counts and tested contacts. Each proof uses an independent Lean project. The local model allows unrestricted choice of the next exterior entry after an exit. The proofs need no translation period or assumption about the rest of the grid. Applying them to a strip requires a separate identification of the local counts and contacts. Neither result settles the existence of a highway.

Run `sh verify.sh` here with Python 3.13 and Lean 4.34.1. Each project independently enumerates the scores, regenerates the coverage tables, compares them with the committed files and checks the proofs with Lake. The two check.log files record successful runs. SHA256SUMS covers the study files except the manifest itself.
