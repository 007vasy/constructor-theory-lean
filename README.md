# Constructor theory in Lean

A Lean 4 formalization of constructor theory, the programme of David Deutsch and
Chiara Marletto in which physical laws are statements about which tasks are
possible and which are impossible, rather than dynamical laws plus initial
conditions.

Sources for the vocabulary:

- David Deutsch, “Constructor theory”, *Synthese* 190 (2013), 4331–4359.
  [arXiv:1210.7439](https://arxiv.org/abs/1210.7439).
- David Deutsch and Chiara Marletto, “Constructor theory of information”,
  *Proceedings of the Royal Society A* 471 (2015), 20140540.
  [arXiv:1405.5563](https://arxiv.org/abs/1405.5563).

The core is milestone 1: the core vocabulary, the algebra of tasks, and the
first theorems about possibility. Later modules (listed under Layout) add toy
treatments of information and cloning, finite distinguishability, and the three
forbidden tasks. It is not a reconstruction of quantum theory, and it does not
treat locality or no-signalling. Known gaps between definitions and the papers
are recorded in [`docs/reviews/2026-12-gemini-adversarial.md`](docs/reviews/2026-12-gemini-adversarial.md)
and machine-checked in `ConstructorTheory/Review/Counterexamples.lean`.
Modelling choices, the split between theorems and hypotheses, and a proposal
for milestone 2 are in [`NOTES.md`](NOTES.md).

## Milestone 1

- A substrate is a type of states. An attribute is a set of states. A task is a
  set of input-attribute to output-attribute pairs.
- A constructor is an abstract witness with a set of attribute pairs it
  performs. Reusability and the exact limit of arbitrarily high accuracy are
  the intended reading, not formalized conditions (see `NOTES.md`). A task is possible when some constructor
  performs it, and impossible otherwise.
- Serial and parallel composition of tasks are defined. Associativity, units,
  transpose, subtasks, disjoint inputs, and the interchange law are proved.
- “Possible tasks compose” is not a theorem. It is stated as two hypotheses
  (the serial and parallel composition principles). Under those hypotheses,
  chains of tasks and both schedules of a parallel-serial composite are
  possible. Countermodels show that neither principle follows from the
  definitions, and that the transpose of a possible task need not be possible.

There is no `sorry` and no Lean `axiom`. The composition principles are
`Prop`s, assumed in the theorems that need them.

## Requirements

- [elan](https://github.com/leanprover/elan), the Lean version manager.
- The repository pins the toolchain in `lean-toolchain`
  (`leanprover/lean4:v4.36.0`) and Mathlib at `v4.36.0`.

Install elan (Linux or macOS):

```sh
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh
```

Restart the shell, or `source "$HOME/.elan/env"`, so that `lake` is on `PATH`.
Windows builds can use the [elan installer](https://github.com/leanprover/elan).

## Build

From a clone of this repository:

```sh
lake exe cache get   # download Mathlib’s precompiled .olean files
lake build
```

`lake exe cache get` needs network access the first time. It fetches the
dependencies recorded in `lake-manifest.json` and the Mathlib build cache.
`lake build` then compiles this project. The cache step is what makes the
Mathlib dependency practical; building Mathlib from source is unnecessary.

Continuous integration (`.github/workflows/ci.yml`) runs the same build with
[`leanprover/lean-action`](https://github.com/leanprover/lean-action).

## Layout

| Path | Contents |
| --- | --- |
| `ConstructorTheory.lean` | Root import. |
| `ConstructorTheory/Basic.lean` | Substrates, attributes, tasks, serial and parallel composition, transpose, subtasks. |
| `ConstructorTheory/Algebra.lean` | Theorems about that algebra. No notion of possibility. |
| `ConstructorTheory/Possibility.lean` | Constructors, `Possible` / `Impossible`, composition principles, and the theorems that use them. |
| `ConstructorTheory/Models.lean` | Consistency and independence models. |
| `ConstructorTheory/QNumber.lean` | q-numbers: Pauli σx, σz do not commute and have no common eigenvector. |
| `ConstructorTheory/CTRestatement.lean` | Laws as possible/impossible tasks (toy): information variables and cloning (no superinformation in the deterministic theory), conservation and irreversibility in a toy thermodynamic theory. |
| `ConstructorTheory/FormalisationGap.lean` | The formalisation gap: breakdown-assumption table, finite substrate vs continuum (Kuypers' droplet), distinguishability needs disjointness. |
| `ConstructorTheory/ClosingTheGap.lean` | Closing the gap: the breakdown schema (`law_fails_iff`), finite distinguishability (FD ⇔ finite energy shells; the continuum violates FD for every energy function), qubit no-cloning and a two-qubit superinformation medium, and the Planck factor. See `docs/formalisation-gap/CLOSING_THE_GAP.md`. |
| `ConstructorTheory/MagicSquare.lean` | Law 23, the Mermin–Peres magic square: no magic table, best pre-assigned win rate 8/9, the two-qubit Pauli square (rows +I, columns −I, compatible contexts). |
| `ConstructorTheory/SpeedLimit.lean` | Finite distinguishability from quantum dynamics: orthogonal families in finite-dimensional subspaces, a speed limit 1 ≤ ⟨E⟩t, distinguishable steps ≤ ⟨E⟩T. |
| `ConstructorTheory/IdenticalParticles.lean` | Identical particles: the swap task (labelled vs symmetric substrate) and Gibbs counting (4^N vs 4^N/C(2N,N) ≤ 2N+1). |
| `ConstructorTheory/Swarm/ThirdTask.lean` | The third forbidden task (T3) as a principle on a theory, with the `Sym2` sanity check. Has no non-degeneracy clause yet. |
| `ConstructorTheory/Review/Counterexamples.lean` | Machine-checked counterexamples from the December 2026 adversarial review: where definitions are weaker than their docs. |
| `docs/formalisation-gap/` | The formalisation gap: Ben's thesis, catalogue of 22 classical laws that fail at the quantum level, the common pattern, q-number and constructor-theoretic restatements, method (Bartosz Naskręcki's harness), sources. |
| `harness/` | Verifier for the formalisation gap: `run_checks.py` (Lean axiom audit, OK/FAIL rows to `results.tsv`) and `build_map.py` (table cross-checked against Lean). |
| `labyrinth/` | The labyrinth map (Naskręcki's labyrinth-exploration, MIT): `knowledge.json`, `events.jsonl`, `sota.json`, `STATUS.md`, `lab.py`. |
| `NOTES.md` | Modelling choices and the milestone 2 proposal. |
| `MAPPING.md` | Each definition and theorem against a sentence from the source papers. |

Names live in the `ConstructorTheory` namespace (`Task`, `Attribute`, `Theory`),
because Lean 4 already uses `Task` for futures. Open `ConstructorTheory` and
`ConstructorTheory.Task` to use the notation:

| Notation | Meaning |
| --- | --- |
| `A ⊑ B` | `A` is a subtask of `B`. |
| `A ⊚ B` | Perform `A`, then `B`. |
| `A ⊗ B` | Perform `A` and `B` on the product substrate. |
| `Aᵀ` | Transpose: swap input and output. |

## License

Apache License 2.0. See [`LICENSE`](LICENSE).
