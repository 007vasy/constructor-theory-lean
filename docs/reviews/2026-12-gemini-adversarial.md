# Adversarial review with a second model family (December 2026)

**Date:** 6 December 2026 (Australia/Melbourne). **Reviewer model:** Gemini 4 Neon (High), run
headless through the Antigravity CLI. **Verifier:** Grok Bot, against `main` at `de5db0f`.

Gemini was used as an advisor, not as ground truth. It received the Lean sources, the README,
NOTES, ROADMAP, MAPPING and the formalisation-gap docs, in four line-numbered chunks, with a
short summary of the Deutsch–Marletto claims. It was asked to rank gaps, smuggled hypotheses,
mismatches with the papers, and overstated docs by severity. Every finding was then checked
against the code. Raw outputs are kept outside the repository.

**Baseline.** `lake build` passes. `harness/run_checks.py` passes 46/46 (standard axioms only).
There is no `sorry`, `admit`, `axiom` or `native_decide` in `ConstructorTheory/`. None of the
findings below is a soundness bug in Lean. They are all about definitions being weaker than
their names, docstrings, or the papers.

Verdicts: **confirmed** (checked, and where marked, proved in Lean), **partly** (real but
overstated, or a design choice already disclosed), **rejected** (wrong).

## Confirmed, with a Lean witness (`ConstructorTheory/Review/Counterexamples.lean`)

1. **`IsQubitSuperinformation` holds in the classical theory** (`ClosingTheGap.lean`, the
   definition near line 418). The blank `b` is unconstrained. With `b = 0`, `kron ψ 0 = 0`, so
   constant maps clone `{|0⟩}` and `{|1⟩}` separately, and no map clones their union.
   Witness: `functional_isQubitSuperinformation`. So `qubit_superinformation` is not yet a
   quantum/classical separation. The docstring's contrast with `functional_no_superinformation`
   compared two different predicates. *Severity: critical for the claim, easy to fix
   (require `ip b b = 1`).*
2. **The isometric ("quantum") qubit theory violates `FDOn` for every energy function.**
   `PerfectlyDistinguishes` asks only for disjoint output sets, and the identity is an isometry,
   so every disjoint family of vectors counts as "perfectly distinguishable", including a
   continuum of mutually non-orthogonal vectors. Witness: `isometric_not_FDOn_qubit`. FD as
   defined is a property of deterministic theories (`functional_fd_iff_finite_shells`), not of
   quantum ones. *Critical for forbidden task (b): the definition must require an information
   variable (or orthogonality) at the output.*
3. **Sharp states are vectors, not rays.** Cloning `{|0⟩, -|0⟩}`, one physical state with two
   global phases, is "impossible". Witness: `qclone_global_phase_impossible`. Disclosed in a
   comment (`ClosingTheGap.lean:46-47`) but its consequence was not. *High.*
4. **`Performs` reads alternative outputs conjunctively.** `MAPPING.md` called
   `T.pairs ⊆ performs C` "the inclusion reading of 'delivers one of the corresponding
   attributes'". It is the opposite: `{x → r, x → s}` with `r`, `s` disjoint is impossible in
   the deterministic theory. Witness: `functional_two_outputs_impossible`. The readings agree
   on functional tasks. *High; MAPPING.md corrected.*
5. **`ThirdForbiddenTask` (Swarm/ThirdTask.lean:74-77) has no non-degeneracy clause.** A
   constant presentation satisfies it. Witness: `thirdForbiddenTask_const`. T3 needs "configurations
   not related by a permutation stay distinguishable", and an `n`-particle model beyond `Sym2`.
   *High for forbidden task (c).*

## Confirmed, documentation or definitional

6. **`IsSuperinformationMedium` / `IsInfoVariable` (CTRestatement.lean:58-67).** One blank `b`
   is fixed outside the negation, so the union is only shown unclonable onto that `b`;
   permutations, `b.Nonempty`, and `X.Nontrivial` are not required. Docstring now says so.
7. **`functional` allows every map** (FormalisationGap.lean:164-166), including the
   irreversible `(s, t) ↦ (s, s)`, which copies without using the blank or disjointness. "Universal
   copying is a theorem of classical physics" overstated this; CT_RESTATEMENT.md also credited
   `functional_no_superinformation` to rows 1, 19, 21. Both reworded.
8. **`SpeedLimit.lean` header.** `orthogonal_steps_le` bounds orthogonal *transitions* between
   adjacent states, not distinct distinguishable states (a qubit flipping back and forth
   satisfies it for any `m`), and lives outside `Theory`. "FD per action, derived" reworded to a
   rate bound. The static half assumes finite dimension, as the file already says.
9. **Planck factor docstring** claimed the UV catastrophe is removed. Only `≤ 1` and `→ 0` are
   proved; tending to 0 is not enough against `ω²` mode density (integrability is needed), and
   the `x → 0` limit is not proved. Reworded.
10. **`RestsOn` / `law_fails_iff`** are logic schemas (`law_fails_iff` is essentially
    `not_forall`, `law_holds_of_assumes` is modus ponens) and are never instantiated for a
    concrete law. Not changed in Lean; noted here.
11. **Stale docs.** ROADMAP said milestone 1 and PR #6 were unmerged and called the composition
    principle a theorem; README called the repo milestone 1 with no information theory; NOTES
    said the countermodels show the two principles independent of each other (they show
    neither follows from the algebra; `serialBreak` also breaks parallel composition);
    `Models.lean` said "Four" models and lists five; CT_RESTATEMENT.md kept "22 laws" and
    "10 of 22" after row 23 was added. All fixed. Remaining "14 of 22" (CT_RESTATEMENT.md:81,
    CLOSING_THE_GAP.md:16) and QNUMBER.md's "18 of 22" need the author to recount; not changed.
12. **`Swarm/ThirdTask.lean` was not built by `lake build`** (not imported from the root).
    Confirmed: importing it failed until it was built explicitly. Now imported.
13. **Qubit cloning docstrings said "information variable"** while only the cloning clause is
    checked (no permutations). Reworded.

## Partly confirmed

14. **`Theory` has no state-level constraints** (no monotonicity in attributes, constructors may
    be empty, `performs` is any pair-set). True, and already disclosed in NOTES and MAPPING;
    it is a deliberate milestone-1 abstraction. The consequence is that general-`Θ` theorems are
    one-line consequences of downward closure. Recorded as a design question, not changed.
15. **`serial` matches attributes by equality, not inclusion; `∅` is an attribute.** True and
    disclosed (MAPPING, NOTES, ROADMAP's null-task note). Gemini's claim that the ROADMAP
    presents this as "stronger" is a misreading: it says D&M's condition is weaker in a
    different sense. The proposal to switch to non-empty attributes is reasonable future work.
16. **`thermo` bakes the laws into the constructor subtype.** True and largely disclosed ("toy").
    Gemini's claim that `toyEnt` is `0` on `Bool × Unit` is not provable (`Bool × Unit = Bool` is
    independent in Lean), but the `S = Bool` case split is fragile. Calling the erasure map
    "heating" is odd physics. Not changed.
17. **`stdIp` gives `0` on every substrate other than `Qubit2`**, so `isometric stdIp` is classical
    elsewhere. True for substrates provably different from `Qubit2`; it is a single-substrate toy.
18. **Gibbs count `M^N / N!`** is the dilute-limit approximation, not the exact count of
    unordered configurations, and no logarithm or limit is formalized. The docstring's entropy
    statement is an informal reading.
19. **`FDOn`'s uniform bound `N` is never used quantitatively.** True; harmless.

## Rejected

20. **"`Mathlib.Basic.Real.Basic` / `Mathlib.Basic.Complex.Basic` will not resolve."** They resolve
    in the pinned Mathlib `v4.36.0`; the build passes.
21. **"`orthogonal_family_finite` smuggles finiteness."** The file states the finite-dimension
    proviso as an assumption about the Hamiltonian; it is not hidden.
22. **"`Possible.subtask` contradicts Deutsch 2013."** Only under the disjunctive reading (finding
    4). Within the repo's conjunctive reading it is correct; the real issue is the mismatch,
    recorded above.
23. Style items (universe-polymorphic `Substrate`, `#print axioms` in library files,
    `maxHeartbeats` in `MagicSquare.lean`, `noncomputable` on `gibbsCount`) are not correctness
    issues. Not acted on.

## What would fix the critical items

- Require a normalised blank (`ip b b = 1`) and at least two states in `IsQubitSuperinformation`,
  then prove `¬ IsQubitSuperinformation functional` for the same predicate.
- Define `PerfectlyDistinguishes` with an information-variable (or orthogonal) output and prove
  FD for a finite-dimensional isometric theory.
- Represent sharp states as rays (or projectors).
- Add a non-degeneracy clause to `ThirdForbiddenTask` and an `n`-particle `Sym` model.
- Decide on the disjunctive reading of `Performs` (sets of acceptable outputs per input).

## On the second model

Gemini 4 Neon found the two most important issues (1 and 2) that the November reviews and the
swarm red-team lane had not reported, and both are now proved. About a third of its findings
were overstated, misread disclosed choices, or were wrong (items 15–23). It should keep being
used as an adversarial reviewer with verification, not as an authority.
