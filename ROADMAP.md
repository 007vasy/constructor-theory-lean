# Roadmap

Lean 4 formalization of Constructor Theory (Deutsch–Marletto), repo
[`007vasy/constructor-theory-lean`](https://github.com/007vasy/constructor-theory-lean).

This file records milestone 1 and the paper queue after it. Order is by how well
each paper fits a Lean formalization of constructor theory itself, not by
scientific importance alone. Sources were checked on 21 November 2026
(Australia/Melbourne).

## Milestone 1 — Core vocabulary (in progress)

Define the basic language of constructor theory in Lean 4, with a mapping table
from each definition and axiom to the sentence in the Deutsch–Marletto papers
it encodes:

- substrate, attribute, task, constructor
- possible versus impossible
- a composition theorem for possible tasks
- README, NOTES, and the mapping table

A coding agent is working on this on a branch. It has not yet been merged to
`main`.

## After milestone 1 — paper queue

### M2 (next): Constructor Theory as Process Theory

- Stefano Gogioso, Vincent Wang-Maścianica, Muhammad Hamza Waseem, Carlo Maria
  Scandolo, and Bob Coecke
- [arXiv:2401.05364](https://arxiv.org/abs/2401.05364) (14 December 2023);
  also [EPTCS 397 (2023), pp. 137–151](https://doi.org/10.4204/EPTCS.397.9)
  (Applied Category Theory 2023)
- **Note.** Closest existing bridge to Lean. Conceivable tasks live in `Rel`,
  the symmetric monoidal category of sets and relations; possible tasks are
  those implemented by a catalytic constructor in a process theory (a strict
  SMC). Mathlib already has symmetric monoidal categories, so this is the
  natural place to give milestone 1 a concrete, compositionally sound model.
- **Lean targets.** Encode a choice of substrates `(C, Σ, Γ)` and the paper's
  definition of a possible task (constructor object, preserved attribute,
  task-inducing process). Prove that sequential and parallel composition of
  possible tasks remain possible, in the sense of the paper. Formalize
  attributes as antichains and the coarse-graining results (Proposition 4.3
  and the embeddings in Remarks 4.4–4.5): coarse-grained tasks form an SMC,
  and state-based tasks embed into them.

### M3: Universal quantum theory from dynamical consistency

- Chiara Marletto and Vlatko Vedral
- [arXiv:2608.17688](https://arxiv.org/abs/2608.17688) (18 August 2026)
- **Note.** A Hamiltonian consistency argument, not a constructor-theoretic
  reconstruction. If one sector is quantum, joint unitary dynamics that
  preserve the canonical algebra rule out treating the other sector as
  classical. Applied to linear gravity coupled to quantized electromagnetism
  or matter. Scientifically close to the quantum-gravity programme, but it
  needs quantum kinematics (CCRs, Heisenberg evolution) more than the
  milestone 1 vocabulary, so it comes after the process-theory model.
- **Lean targets.** Start with a finite-dimensional or Weyl-algebra toy of two
  coupled oscillators, not unbounded operators on infinite-dimensional Hilbert
  space. Prove a schematic no-go: if oscillator 1 has a non-commuting
  `[x, p]`, and the joint dynamics are of the paper's first coupling form,
  then oscillator 2 cannot be represented by commuting c-numbers if the
  equal-time CCR of oscillator 1 is to be preserved. Leave the continuum and
  field cases as later stretch goals.

### M4 (conditional): The Boundary of the Possible

- The Institute for Applied Ontological Mathematics (IAOM). A July 2026
  ResearchGate posting also lists Richard Goodman. Self-published preprint;
  not peer reviewed.
- [Zenodo record 23303926](https://zenodo.org/records/23303926),
  DOI [10.5281/zenodo.23303926](https://doi.org/10.5281/zenodo.23303926),
  posted 11 October 2026 (PDF dated July 2026)
- **Note.** Technically closest in spirit to an executable Lean model: tasks
  are demanded transformations of Lafont interaction nets; possible iff local
  rewrites realize the demand; impossible iff a conserved quantity forbids
  it. It cites Deutsch–Marletto and the 2026 survey *Tests of constructor
  theory* (arXiv:2606.07352), and claims Lean-checked theorems for the
  "ultimate law", no-cloning, duration, a universality threshold, and Born-rule
  necessity. Treat these claims as unverified until the Lean sources are
  public. The paper withholds the proofs and asks the reader to trust a
  cryptographic hash; IAOM is a new Michigan institute (incorporated May 2026)
  and its reports are not journal-refereed. Do not start this milestone until
  the formalization can be inspected independently.
- **Lean targets (only after sources are public).** Interaction-net substrate
  and rewrite relation; impossibility criterion (conserved invariant);
  task distance as a pseudometric; co-Heyting boundary operator; the adjacency
  form of the ultimate law (every possible task has an impossible neighbour at
  distance one). Compare each definition with the Deutsch–Marletto mapping
  table from milestone 1 before taking any theorem as a theorem of constructor
  theory.

## Closing the gap (side track, opened 22 Nov 2026)

See `docs/formalisation-gap/CLOSING_THE_GAP.md`. Done: breakdown schema, finite
distinguishability ⇔ discreteness for deterministic theories, two-qubit superinformation,
Planck factor (`ClosingTheGap.lean`); law 23 magic square (`MagicSquare.lean`); FD from a
quantum speed limit, constant 1 (`SpeedLimit.lean`); identical-particle refutation attempt
(`IdenticalParticles.lean`, verdict in §6.3). Next:

- Spin–statistics in constructor-theoretic terms (can forbidden task (c) and its sign be
  derived?).
- Sharp Margolus–Levitin constant π/2.
- A cost-valued (quantitative) possibility predicate, for rates and coefficients.

## Candidate law from gravity: finite distinguishability of a bounded causal diamond (opened 27 Nov 2026, retried 6 Dec 2026)

Source: Venkatesa Chandrasekaran, *An algebraic quantization of gravity from the null cone*,
[arXiv:2611.34924](https://arxiv.org/abs/2611.34924). **Now read in v3** (revised 3 Dec 2026,
115 pp); equation numbers below are v3. Current note:
[`docs/reformulations/null-cone-quantization-CT-v2.md`](docs/reformulations/null-cone-quantization-CT-v2.md)
(the 27 Nov note, [`null-cone-quantization-CT.md`](docs/reformulations/null-cone-quantization-CT.md),
used v1 numbering and is kept for history; v2 §8 maps its numbers to v3). Lean:
[`ConstructorTheory/NullCone.lean`](ConstructorTheory/NullCone.lean), in the root import and in the
harness.

- **Candidate law L-NC1.** For a macroscopic 4D vacuum causal diamond whose gravitational clock
  reading is at most `ℓ`, perfectly distinguishing infinitely many attributes is impossible.
  - Paper: `H_D = 1[0,ℓ(D)](ū*) H_ω` ((5.6)–(5.7)) is finite-dimensional (§5.3, (5.44c)). The area
    is bounded by `4πℓ(D)²/(1−ε)²` (5.26d). Regime `ℓ_P ≪ Δu ≪ d ≪ b ≪ R_c` (5.31); footnote 27
    extends to shorter clock intervals.
- **Status: a sharper reframing, not a derivation.** Blocked on (1) a task-level counterpart of
  focusing that does not just postulate L-NC1, and (2) a task-level replacement for the numerical
  half of §5.3 (focusing bounds only area; at fixed area the Fock space is still
  infinite-dimensional).
  - App. E does not give finiteness on its own: condition 5 on the diamond's cut reduces to
    `Tr 1_{H_D} < ∞` (cf. (E.17)).
  - The §5.3 proof is formalised as a skeleton: closed-cut gluing with a positive uncut amplitude
    (`glue_pos`) plus the cycle construction (`cycles`) ⇒ finite basis ⇒ FD
    (`finite_of_eventually_pos`, `GluedDiamond.fd`).
  - The closed-cut gluing step is a trace over `H_D`, which (4.52)–(4.53) do not cover. Read with a
    finite uncut normalisation it is equivalent to the conclusion; read as "eventually positive"
    (limit possibly `+∞`, or normalised) it is an extra axiom, and the sign argument is then
    genuinely needed.
  - Count: `d_D ≤ e^{s*} Z_{D,1}` with `s* = πℓ²/(G_Nħ(1−ε)²)` ((5.35a)–(5.35c), (5.44b);
    `card_le_of_trace_bound`). `Z_{D,1}` is bounded only asymptotically for large Schwarzschild
    black holes ((5.63), (5.67)), so no explicit `N(ℓ)`. One-loop lead via (D.47)–(D.49): v2 note §7.
- **Ties to forbidden task (b) / `SpeedLimit.lean`.** `NullConeDiamond.fd` discharges the
  finite-dimensionality proviso of `orthogonal_family_finite` from a `finiteDim` hypothesis, and
  `GluedDiamond.fd` from the two §5.3 inputs, with clock reading (size) as the resource.
- **Inputs (v3).** Cut-independence (App. E cond. 1; the most CT-friendly input, but used as an
  equality of real amplitudes). 4D focusing `Ξ ≥ 0` (3.26c), area bound (5.26d), boost weight
  (5.28b), (5.35c). One-loop two-point function ((5.31)–(5.34), (5.41a)–(5.42b); App. F.3 at finite
  `G_N`). Representation
  choices left open in v3: `ω` (fn 25, §7.1) and the clock ordering (§7.3). Self-adjointness of
  the clock (§7.2: "remains to be done").
- **Variation test.** In JT gravity a bounded diamond has infinitely many orthogonal states
  ((2.14a)–(2.14c), (2.17b)). In Lean only an ℓ²(ℕ) stand-in is used (`infShell_not_fd`).
- **Timers.** The light-ray clock is not a D&M timer (not isolated, not a running constructor, no
  static halt attribute in finite dimension). L-NC1 can be stated only relative to an external,
  approximate reference timer (v2 note §5).

### Retry with a future model (null-cone CT reformulation)

**Retried 6 Dec 2026 with Gemini 4 Neon (High) as a second model family** (Antigravity CLI; three
rounds: derivation attempt, self-attack, review). Outcome: v2 note and `NullCone.lean` above.

Done in this retry:
- re-based every reference on arXiv v3 and checked each cited label against the v3 text; mapped
  the 27 Nov v1 numbers (v2 note §8);
- tried the derivation from App. E: it is circular for the diamond (see above);
- isolated the logical skeleton of §5.3 and found the closed-cut gluing gap;
- reduced the explicit bound to one number: `d_D ≤ e^{s*} Z_{D,1}`;
- moved the Lean into the repo (it now compiles, with full proofs, and the harness passes);
- tested the light-ray clock against D&M timers and recorded why it is not one.

Still open:
- a task-level principle that does the work of focusing without postulating L-NC1 (blocker 1);
- a task-level replacement for the numerical half of §5.3 (closed-cut convergence, signed
  observable, boost weight and correlator), since focusing bounds only area (blocker 2);
- whether the closed-cut gluing postulate follows from the paper's axioms (cf. v3 §7.3–7.4);
- a non-asymptotic bound on `Z_{D,1}` (v3 has only large-Schwarzschild (5.63), (5.67), (5.69)),
  hence an explicit `N(ℓ)`; the one-loop lead from (D.47)–(D.49) (v2 note §7) needs checking;
- representation independence (`ω`, clock ordering);
- replace the ℓ²(ℕ) stand-in by the JT shells (2.13c) and family (2.14a)–(2.14c);
- matter, and anything for the Marletto–Vedral witness or BMV rates (v3 is vacuum gravity).

## Candidate milestone: constructor theory of time (timers, null constructors)

David Deutsch and Chiara Marletto, *Constructor theory of time*,
[arXiv:2505.08692](https://arxiv.org/abs/2505.08692) (v1 13 May 2025; v3 June 2026), published 11
November 2026 as [J. Phys. Commun. 10 115003](https://doi.org/10.1088/2399-6528/aebd39). Read in
full (arXiv v3, §§1–9).

This replaces the earlier one-paragraph mention under "Related". It is a better constructor-theoretic
sequel than M3 or M4, because it uses only the milestone 1 vocabulary. It is also the bridge that
was hoped to let L-NC1 measure diamond size as a *duration*. The 6 Dec retry found that the
light-ray clock (3.27) is not a D&M timer; see §5 of the v2 null-cone note.

- **Provable now from the repo** (the null-task lemma was checked in a scratch build).
  - D&M §5's argument that the null task is possible. Under `SerialCompositionPrinciple`, if
    `{a → b}` and `{c → d}` are possible with `b ≠ c`, then their serial composite is
    `Task.empty S` and is possible. The repo's `serial` matches on attribute *equality*, so
    `b ≠ c` suffices. This is weaker than D&M's `b ∩ c = ∅`.
  - Note that `Possible.empty_of_nonempty` already makes the empty task trivially possible on any
    substrate that has a constructor. The repo's empty task is per substrate, whereas D&M's null
    task "has no substrate". Record the mismatch.
- **Definitions to add.**
  - `Timer`: a substrate with attributes `zero`, `run`, `one` and a halt flag, with
    `zero, run, one` pairwise disjoint and the halt flag distinguishable (via `readout` /
    `PerfectlyDistinguishes`).
  - The composite `[C_t ⊕ C_t']_t` on the product substrate.
  - "Same duration" as the relation given by D&M (9).
- **Assumed (hypotheses, as `Prop`s like the composition principles).**
  - Isolation: the possibility of tasks on `S` depends only on `S`'s attributes. This needs a
    notion of environment that the repo lacks.
  - Staticity of `one`.
  - D&M conditions (8) and (9) for a family `C_t`.
  - The synchrony of isolated identical timers, which D&M derive informally from isolation.
- **Provable from those hypotheses.**
  - "Same duration" is an equivalence relation.
  - Durations are labels of its classes.
  - Synchrony gives `(x,x) → (y,z)` impossible for `y ≠ z` on `C ⊕ C`.
  - A toy model, such as a counter with Poincaré-style recurrence (D&M footnote 3), that satisfies
    the conditions only approximately. This would show they are not vacuous.
- **Not formalizable yet.** Dynamics as a limit of timer-relative increments (D&M (10)–(11)) needs
  the cost-valued possibility predicate from "Closing the gap" and a metric on attributes.
