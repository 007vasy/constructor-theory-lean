# Chiara Marletto Constructor Theory Papers — Lean 4 Mapping

This document maps the formalization of Chiara Marletto's constructor theory (CT) papers
under `ConstructorTheory/Marletto/` against the source manuscripts in
`/workspace/ct-marletto/papers/`.

All 12 modules compile cleanly under `lake build` (Lean `v4.36.0`, Mathlib `v4.36.0`,
4952 jobs) with **zero errors, zero warnings, zero `sorry`, zero `admit`, zero
`native_decide`, and zero custom Lean `axiom` declarations**. Physical principles and
domain hypotheses are declared explicitly as `Prop` predicates or `structure` fields,
matching milestone 1 (`ConstructorTheory/Basic.lean`, `Algebra.lean`, `Possibility.lean`).

---

## 1. Candidate Screening & Inclusion Decisions

All 14 candidate texts in `/workspace/ct-marletto/papers/` were read in full against both
`.txt` and companion `.pdf` files.

### Included Constructor Theory Papers (12 modules, in dependency order)

| # | arXiv ID | Paper | Lean Module | Category |
|---|---|---|---|---|
| 1 | `1405.5563` | D. Deutsch & C. Marletto, *Constructor Theory of Information* (*Proc. R. Soc. A* 471, 2015) | `ConstructorTheory/Marletto/Information.lean` | Core CT |
| 2 | `1407.0681` | C. Marletto, *Constructor Theory of Life* (*J. R. Soc. Interface* 12, 2015) | `ConstructorTheory/Marletto/Life.lean` | Core CT |
| 3 | `1507.03287` | C. Marletto, *Constructor Theory of Probability* (*Proc. R. Soc. A* 472, 2016) | `ConstructorTheory/Marletto/Probability.lean` | Core CT |
| 4 | `1608.02625` | C. Marletto, *Constructor Theory of Thermodynamics* (*Proc. R. Soc. A* 473, 2017) | `ConstructorTheory/Marletto/Thermodynamics.lean` | Core CT |
| 5 | `1703.04325` | C. Marletto & V. Vedral, *Why we need to quantise everything, including gravity* (*npj Quantum Inf.* 3, 2017) | `ConstructorTheory/Marletto/QuantiseEverything.lean` | Applied CTI |
| 6 | `2003.07974` | C. Marletto & V. Vedral, *Witnessing non-classicality beyond quantum theory* (*Phys. Rev. D* 102, 2020) | `ConstructorTheory/Marletto/WitnessBeyondQT.lean` | Applied CTI |
| 7 | `2009.04588` | C. Marletto, *The information-theoretic foundation of thermodynamic work extraction* (*J. Phys. Commun.* 6, 2022) | `ConstructorTheory/Marletto/WorkExtraction.lean` | Applied CT |
| 8 | `2009.14649` | C. Marletto, V. Vedral, L. Knoll et al., *Emergence of Constructor-based Irreversibility in Quantum Systems* (*Phys. Rev. Lett.* 128, 2022) | `ConstructorTheory/Marletto/Irreversibility.lean` | Applied CT (Quantum Model) |
| 9 | `2205.11310` | M. Violaris & C. Marletto, *The irreversibility cost of purifying Szilard's engine* (*New J. Phys.* 24, 2022) | `ConstructorTheory/Marletto/SzilardErasure.lean` | Applied CT (Quantum Model) |
| 10 | `2411.01285` | G. Di Pietra, V. Vedral & C. Marletto, *On the Role of Locality in the Bose-Marletto-Vedral Effect* (2024) | `ConstructorTheory/Marletto/LocalityBMV.lean` | Applied CTI (Foundations) |
| 11 | `2505.08692` | D. Deutsch & C. Marletto, *Constructor theory of time* (*J. Phys. Commun.* 10, 2026) | `ConstructorTheory/Marletto/Time.lean` | Core CT |
| 12 | `2606.07352` | C. Marletto, D. Deutsch & V. Vedral, *Tests of constructor theory* (2026) | `ConstructorTheory/Marletto/TestsOfCT.lean` | CT Survey + App. A.2 & §4.3 |

### Excluded Candidates & Root Dependency

| arXiv ID | Paper | Disposition | Reason |
|---|---|---|---|
| `1210.7439` | D. Deutsch, *Constructor Theory* (*Synthese* 190, 2013) | **Root dependency (not a Marletto paper)** | Solo Deutsch founding paper; core vocabulary already lives in `ConstructorTheory/Basic.lean`, `Algebra.lean`, `Possibility.lean` (see root `MAPPING.md`). |
| `1707.06036` | C. Marletto & V. Vedral, *Gravitationally-induced entanglement between two massive particles is sufficient evidence of quantum effects in gravity* (*Phys. Rev. Lett.* 119, 2017) | **Excluded (not a CT proof)** | Although conceptually inspired by `1703.04325`, its theoretical argument (p. 2) is strictly in standard QM (Pauli operators, classical bit $q_z^{(C)} = I_{12} \otimes \sigma_z$, and bipartite density-operator separability), followed by a Mach-Zehnder interferometry proposal (pp. 3–4) and a linearised quantum-gravity coherent-state model (SI, pp. 4–6). Marletto & Vedral themselves note in `2003.07974` (p. 1) that `1707.06036`'s proof was still expressed via quantum density operators; `2003.07974` supplies the actual constructor-theoretic formulation and proof. |

*(Note: Three non-CT Marletto papers mentioned in the earlier partial inventory `gemini-inventory.txt` — `1610.04773` Page–Wootters QM, `2210.09050` conceptual/philosophical determinism, and `2608.17688` Hamiltonian oscillator CCR consistency — were not in the candidate folder and are likewise non-CT.)*

---

## 2. Per-Paper Detailed Mapping

### Paper 1: `1405.5563` — *Constructor Theory of Information*
- **Module**: `ConstructorTheory/Marletto/Information.lean`
- **Namespace**: `ConstructorTheory.Marletto.Information`

| Lean Declaration | Kind | Paper Ref | Role / Notes |
|---|---|---|---|
| `singleTask`, `IsVariable`, `SharpInState`, `SharpOn`, `unionAttr`, `PossibleWithSideEffects` | Definition | §2, §6 | Single-pair tasks, disjoint-attribute variables, sharpness, `u_X`, and possibility with side-effects `𝔄✓_`. |
| `permTask`, `IsComputationVar`, `IsComputationMedium`, `cloneTask`, `IsClonable`, `IsInfoVar`, `IsInfoMedium`, `prodVar` | Definition | §3–4, eq. (3) | Computation variables, cloning tasks, information variables/media, and product variables. |
| `measureTask`, `IsNonPerturbing`, `IsDistinguishable`, `Dist`, `bar`, `doubleBar`, `IsMaximalVar` | Definition | §5–6, eqs. (4)–(5) | Distinguishability `x ⊥ y`, measurability, bar `x̄`, double bar `x̄̄`, maximality. |
| `InputShrinkDist`, `DistDisjoint`, `PrincipleII_Locality`, `PrincipleIII_Interoperability`, `PrincipleIV_PairwiseDist`, `PrincipleV_StatewiseDist`, `InfoVarOfDistinguishable`, `PrincipleIX_CloneImpliesDist`, `PrincipleIX_RepeatedMeasImpliesDist`, `MeasurementConsistency` | Hypothesis (`Prop` / `structure`) | §2, §6, §8 | Explicit encodings of Principles II–IX and standard constructor-closure assumptions. |
| `IsObservable`, `IsInfoObservable`, `IsSuperinfoMedium`, `supportVar`, `LocallyDistinguishablePair` | Definition | §6–8 | Observables, superinformation media, support `X_y`, local distinguishability. |
| `Dist.symm`, `IsDistinguishable.dist_of_ne`, `infoVar_nonperturbing_measurable`, `IsInfoVar.isDistinguishable` | Proved theorem | §5 | Symmetry of `⊥`, cloning implements non-perturbing measurement, info vars are distinguishable. |
| `bar_antitone`, `boolean_distinguishable`, `subset_doubleBar`, `tripleBar_eq_bar`, `boolean_disjoint`, `boolean_maximal`, `doubleBar_empty` | Proved theorem | §6, fn. 1 | Galois-closure properties of `bar`, `x̄̄̄ = x̄`, distinguishability (using Principle V — fixing §6's citation of IV) and maximality of `{x, x̄}`. |
| `observable_iff_doubleBar_eq` | Proved theorem | §6, Fig. 1 | Under Principle VIII, measurable `X` is an observable iff `∀ x ∈ X, x̄̄ = x`. |
| `exists_not_dist_of_superinfo` | Proved theorem | §8.1 (Thm 8.1) | Superinformation media have `x ∈ X, y ∈ Y` with `¬ Dist Θ x y`. |
| `sharpness_undetectable` | Proved theorem | §8.2 (Thm 8.2) | Impossible to distinguish `u_X` from `u_Y`. |
| `no_cloning_superinfo` | Proved theorem | §8.3 (Thm 8.3) | Under Principle IX, `X ∪ Y` is not clonable. |
| `no_joint_sharpness` | Proved theorem | §8.4 (Thm 8.4) | Incompatible observables cannot be simultaneously sharp. |
| `unpredictability_no_sharp_output`, `support_nontrivial` | Proved theorem | §8.5 (Thm 8.5) | No sharp output `'x'` on `y`; `|supportVar Θ X y| ≥ 2`. |
| `measurement_perturbation` | Proved theorem | §8.6 (Thm 8.6, eq. (6)) | Irreducible perturbation by measurement of `X_y` on `y`. |
| `consecutive_measurements_consistent` | Proved theorem | §8.7 (Thm 8.7, eqs. (7)–(8)) | Consecutive non-perturbing measurements agree via Boolean observable `{x̄̄_y, x̄_y}`. |
| `locally_inaccessible_info` | Proved theorem | §8.9 (Thm 8.9, eqs. (9)–(10)) | Coherent superinformation media admit globally distinguishable pairs not locally distinguishable. |

- **Left out and why**: Infinite ensemble topology `S^(∞)` and accuracy convergence (abstracted into `PrincipleIX_CloneImpliesDist` and `PrincipleIX_RepeatedMeasImpliesDist`); unproved upper bound on additivity of classical information capacity (§4, p. 10); classical universality circuit construction on finite integers (§6, p. 14). Also note §8.7 eq. (7) requires `|X - X_y| ≠ 1` for a fixed-point-free permutation, avoided here by formulating the verifier directly as a measurer of the Boolean observable.

---

### Paper 2: `1407.0681` — *Constructor Theory of Life*
- **Module**: `ConstructorTheory/Marletto/Life.lean`
- **Namespace**: `ConstructorTheory.Marletto.Life`

| Lean Declaration | Kind | Paper Ref | Role / Notes |
|---|---|---|---|
| `replicationTask`, `selfReproTask` | Definition | §2, eqs. (1)–(2) | Replication and self-reproduction tasks. |
| `NoDesignLaws` | Hypothesis (`structure`) | §2, p. 8 (ND1–ND2) | Elementary tasks vs. generic constructors; generic constructors perform only elementary tasks. |
| `ProgrammableConstructor`, `RecipeTree`, `RecipeTree.eval`, `appearanceOfDesign` | Definition | §2.1, §3.1, §3.1.1 | Programmable vehicles, hierarchical recipe trees, additive appearance-of-design measure. |
| `ReplicatorVehicle` | Hypothesis / Architecture (`structure`) | §3.2, eq. (3), Fig. 2 | Recipe info variable + universal copier (copy phase) + vehicle builder (construction phase). |
| `non_elementary_needs_non_generic` | Proved theorem | §3.1 (Claim 3.1) | Under no-design laws, any constructor performing a non-elementary task is non-generic. |
| `recipeTree_possible`, `appearanceOfDesign_additive` | Proved theorem | §3.1, §3.1.1 | Possible elementary leaves compose to possible tasks; appearance of design is additive (non-multiplicative). |
| `replicator_vehicle_self_reproduction` | Proved theorem | §3.2 (Claim 3.2, eq. (3)) | Copy phase + construction phase compose serially to achieve full self-reproduction with heredity. |
| `quantum_rv_orthogonality_forced` | Proved theorem | §4.2, p. 24, eq. (4) | Unitarity of eq. (4) + orthogonal vehicle subspaces forces orthogonal replicator subspaces. |
| `quantum_rv_dimension_bound` | Proved theorem | §4.2, p. 24 | Subspace rank/dimension feasibility inequality for eq. (4). |
| `bitXor`, `qubitCopy`, `qubitBuild`, `qubitCopy_involutive`, `qubitBuild_involutive`, `qubitRV_reproduces_with_heredity` | Definition + Proved theorem | §4.2, p. 25, eq. (4) | Explicit qubit CNOT-copy + controlled-build involutive bijection model realizing self-reproduction and heredity (fixing the shadowed index typo in `U_s` on p. 25). |

- **Left out and why**: Qualitative evolutionary arguments of §3.1–3.3 (finite wear-out times, analogue error catastrophe, and natural selection from naked replicators) require choosing an explicit noise/error-threshold dynamics model not formally specified in the paper.

---

### Paper 3: `1507.03287` — *Constructor Theory of Probability*
- **Module**: `ConstructorTheory/Marletto/Probability.lean`
- **Namespace**: `ConstructorTheory.Marletto.Probability`

| Lean Declaration | Kind | Paper Ref | Role / Notes |
|---|---|---|---|
| `GeneralizedMixture` | Definition | §3, p. 18 | Attribute in `H`, or disjoint/indistinguishable from `H` inside `doubleBar (unionAttr H)`. |
| `XPredictor` | Hypothesis / Interface (`structure`) | §4, pp. 21–22 | Abstract interface of an `X`-predictor with comparer semantics. |
| `XPartitionOfUnity` | Hypothesis (`structure`) | §5, E1–E2 | Axiomatized probability-simplex labels and permutation equivariance (avoiding unconstructed `S^(∞)` topology). |
| `GameValuation` | Hypothesis (`structure`) | §7.1–7.2, A1–A2, P3–P5 | Automaton player valuation satisfying certainty, relabelling, and shift rule (eq. (12)). |
| `post_measurement_not_sharp`, `post_measurement_not_dist` | Proved theorem | §3 (Thm 1) | Post-measurement target `b_y` is not sharp in `X_y` and not distinguishable from `'x'`. |
| `superinfo_unpredictability` | Proved theorem | §4 (Thm 2) | No `X`-predictor exists for `supportVar Θ X y ∪ {y}` (`IsEmpty (XPredictor ...)`). |
| `equal_weight_half_of_R1_R2` | Proved theorem | §6 (Thm 3, R1–R2) | 2-outcome swap-invariant support forces `weight y i₁ = weight y i₂ = 1/2`. |
| `val_reflection`, `val_zero_of_reflection_invariant` | Proved theorem | §7.2 (P6, eqs. (14)–(15)) | Zero-sum reflection rule `V(z, -x) = -V(z, x)` and vanishing on reflection-invariant states. |
| `born_rule_equal_two` | Proved theorem | §7.3 (Thm 5, eqs. (17)–(18)) | Equal-weight 2-outcome Born rule `V(y, x) = (x true + x false) / 2`. |
| `born_rule_equal_n` | Proved theorem | App., eq. (19) | Equal-weight `n`-outcome Born rule `V x = (∑ x_i) / n` via cyclic-shift additivity. |
| `born_rule_rational_two` | Proved theorem | App., eqs. (20)–(21) | Rational unequal-weight 2-outcome rule `(m/n) x₁ + ((n-m)/n) x₂` via zero-sum ancillas. |
| `born_rule_rational_general` | Proved theorem | §7.3, eq. (16) | General finite rational expectation rule `∑ (c_j / n) x_j`. |

- **Left out and why**: Infinite ensemble limit construction of E1–E2 (paper assumes an unspecified topology on `S^(∞)`); derivation of P5 ("equal value") from A2 alone (informal step on pp. 39–40); irrational/continuum extension (deferred by the paper itself to Deutsch 1999 via payoff-dominance monotonicity).

---

### Paper 4: `1608.02625` — *Constructor Theory of Thermodynamics*
- **Module**: `ConstructorTheory/Marletto/Thermodynamics.lean`
- **Namespace**: `ConstructorTheory.Marletto.Thermodynamics`

| Lean Declaration | Kind | Paper Ref | Role / Notes |
|---|---|---|---|
| `IsLike`, `SerialIsLike` | Definition | §4, p. 22 | Parallel (`≃`) and serial (`≃̇`) is-like task relations. |
| `SwapPossible`, `CatalysisCancellation`, `StabilizationPossible`, `ConditionalComposition` | Hypothesis (`Prop`) | §2.1, §4, §6 | Explicit structural principles (including catalysis cancellation implicit on p. 22 and conditional composition implicit on p. 37). |
| `ConservationLaw` | Hypothesis (`structure`) | §4, p. 25 (Principle VIII) | Additive real energy `U` with `U x ≠ U y → Impossible {x → y}`. |
| `WorkTriple`, `WorkPair`, `AdiabaticallyPossible`, `AdiabaticallyImpossible` | Definition / Hypothesis | §5, pp. 27–34 | 3-fold work variables, work pairs, and adiabatic possibility `✓__`. |
| `IsQuasiHeatPair`, `AdiabaticIsLike`, `CTEntropy`, `ZerothLaw`, `MatchedHeatTriple` | Definition / Hypothesis | §6, pp. 34–42 | Quasi-heat media, CT entropy `S`, Zeroth Law (Principle X), and Second Law + Heat Condition 4 matched heat triple. |
| `isLike_implies_serialIsLike`, `serialIsLike_implies_isLike`, `isLike_refl_single`, `isLike_symm_single`, `isLike_trichotomy` | Proved theorem | §4 (Thm 2a–2b, Fig. 2) | Equivalence of parallel and serial is-like relations, reflexivity/symmetry, and 3-way class trichotomy. |
| `energy_bounded_of_conservation` | Proved theorem | §4 (Thm 3, pp. 25–26) | Unbounded reusable energy source contradicts Principle VIII. |
| `workPair_adiabatically_reversible`, `quasiHeat_not_work` | Proved theorem | §5–6 (Thm 5, pp. 34–35) | Work pairs are adiabatically reversible; no quasi-heat pair is a work pair. |
| `no_joint_engine_refrigerator` | Proved theorem | §6 (Thm 6, p. 36) | Union of forward engine and reverse refrigerator tasks on heat media is impossible. |
| `entropy_zero_on_work`, `entropy_refines_impotence`, `entropy_nonzero_of_adiabatic_irreversible` | Proved theorem | §6 (Thm 7, pp. 40–41) | `ΔS = 0` on work pairs; law-of-impotence tasks and adiabatically irreversible tasks satisfy `ΔS ≠ 0`. |
| `kelvin_second_law` | Proved theorem | §7 (Thm 8, pp. 42–43) | `{h₀ → w₀}ˣ` (streamlined direct contradiction with Heat Condition 4 via `ConditionalComposition` + Zeroth Law X + work swaps). |
| `first_law_energy_balance` | Proved theorem | §7 (Thm 9, pp. 43–44) | `ΔU = đW + đQ` from Principle VIII and additivity of `U`. |

- **Left out and why**: Infinite-replica derivation of work-variable distinguishability (formalized in full in `WorkExtraction.lean`, Paper 7); Lieb–Yngvason-style representation theorem deriving `U, S` from `≃, ≅` (assumed rather than proved in `1608.02625` itself); quantum thermal-state consistency checks. Paper typos noted and fixed: `x₀ ∈ W⁽²⁾` in First Law eq. (4), `i ≠ j` in Work Condition 1, and explicit 3-fold `MatchedHeatTriple` alignment in Kelvin's proof.

---

### Paper 5: `1703.04325` — *Why we need to quantise everything, including gravity*
- **Module**: `ConstructorTheory/Marletto/QuantiseEverything.lean`
- **Namespace**: `ConstructorTheory.Marletto.QuantiseEverything`

| Lean Declaration | Kind | Paper Ref | Role / Notes |
|---|---|---|---|
| `IsClassicalSector` | Definition | p. 2, col. 2 | Information medium that is NOT a superinformation medium. |
| `HybridCoupling` | Hypothesis (`structure`) | pp. 3–4, eq. (4), Fig. 1 | Encodes `S_Q` (binary `X, Z`), `S_C` (binary `T`), `M_T ∘ M_Z` induced attributes `R = {r₁, r₂}`, sharpness/distinguishability pullbacks, and distinguishing-measurer property. |
| `induced_disjoint_from_T`, `induced_not_dist_from_T` | Proved theorem | p. 3, col. 2 (Steps 5.1–5.2) | `r₁, r₂` are disjoint from and indistinguishable from `t₁, t₂`. |
| `hybrid_classical_must_be_superinfo` | Proved theorem | pp. 3–4 (Main Thm) | `S_C` is a superinformation medium with complementary observables `T, R`, contradicting `IsClassicalSector`. |

- **Left out and why**: The qubit–rebit Bloch-sphere superdense coding and teleportation protocols on p. 4 col. 2 (purely finite-dimensional Hilbert-space QIT illustrations rather than CT axioms/theorems).

---

### Paper 6: `2003.07974` — *Witnessing non-classicality beyond quantum theory*
- **Module**: `ConstructorTheory/Marletto/WitnessBeyondQT.lean`
- **Namespace**: `ConstructorTheory.Marletto.WitnessBeyondQT`

| Lean Declaration | Kind | Paper Ref | Role / Notes |
|---|---|---|---|
| `NonClassical` | Definition (`structure`) | §3, p. 4, col. 1 | Exact 3-condition CTI definition of a non-classical substrate (strictly weaker than `IsSuperinfoMedium`). |
| `EntanglementWitnessSetup` | Hypothesis (`structure`) | §4, pp. 4–5, eqs. (8)–(11) | Mediator `M`, probes `Q_A, Q_B`, local 2-step decomposition `T₁, T₂`, Principle 1 Locality collapse of `T₂`, and same-constructor coupling `T₁ ∪ T_M` (fixing paper's `T₂ ∪ T_M` typo on p. 5). |
| `witness_cond1_distinct_mediator_states` | Proved theorem | §4, p. 5 (Cond. 1) | Locality + joint vs. single-probe distinguishability forces `m_plus ≠ m_minus`. |
| `witness_cond2_disjoint_from_T`, `witness_cond2_union_not_dist` | Proved theorem | §4, p. 5 (Cond. 2) | `V = {{m_plus}, {m_minus}}` is disjoint from `T` and `V ∪ T` is not distinguishable. |
| `general_witness_theorem` | Proved theorem (constructive `def`) | §4, pp. 4–6 (Thm 1) | Local entanglement-mediating `M` satisfies `NonClassical Θ MC M`. |

- **Left out and why**: Pedagogical 3-qubit Schrödinger/Heisenberg example (§2, eqs. (1)–(2)) and Bell-inequality LHV discussion (§5, p. 6).

---

### Paper 7: `2009.04588` — *The information-theoretic foundation of thermodynamic work extraction*
- **Module**: `ConstructorTheory/Marletto/WorkExtraction.lean`
- **Namespace**: `ConstructorTheory.Marletto.WorkExtraction`

| Lean Declaration | Kind | Paper Ref | Role / Notes |
|---|---|---|---|
| `WorkMedium2009`, `ApplyToRegs13`, `IterSub`, `iterIn`, `iterOut`, `AsymptoticDistPrinciple`, `DeterministicWorkExtraction` | Definition / Hypothesis | §2, eqs. (2)–(4), App. A | Eq. (2) work medium, 3-register wiring, iterated substrate `Q × (Q×Q)^n`, asymptotic distinguishability, deterministic work extraction eq. (3). |
| `work_two_step_cycle` | Proved theorem | p. 4 (`n = 1` of eq. (4)) | Derives the implicit 2-step catalytic cycle on `(Q × Q) × Q` purely from eq. (2) + serial/parallel composition. |
| `work_output_pairs_disjoint`, `work_n_copy_generation` | Proved theorem | p. 4, eq. (4) | Disjointness of `(w₊ × w₋)` and `(w₋ × w₊)`, and eq. (4) for all `n : ℕ` by induction. |
| `work_variable_distinguishable` | Proved theorem | p. 4 (Thm 1) | Every work variable `{w₊, w₀}` is distinguishable (notice eq. (2)(i) energy conservation is not even needed!). |
| `deterministic_work_extraction_implies_distinguishable` | Proved theorem | p. 4 (Corollary) | Deterministic work extraction from `X` implies `X` is pairwise (and under Principle IV, jointly) distinguishable. |
| `appendix_C_orthogonality` | Proved theorem | App. C, eqs. (8)–(10) | Hilbert-space proof: `‖⟪P₁, P₂⟫‖ ≤ c^n` for `0 ≤ c < 1` forces `⟪P₁, P₂⟫ = 0`. |

- **Left out and why**: Finite-dimensional compactness step deriving `‖T₁ T₂‖ < 1` from `range T₁ ⊓ range T₂ = ⊥` (note this fails in infinite dimension; abstracted cleanly as the scalar contraction hypothesis `0 ≤ c < 1` in `appendix_C_orthogonality`); Appendix B task-equivalence classes (already formalized in `Thermodynamics.lean`).

---

### Paper 8: `2009.14649` — *Emergence of Constructor-based Irreversibility in Quantum Systems*
- **Module**: `ConstructorTheory/Marletto/Irreversibility.lean`
- **Namespace**: `ConstructorTheory.Marletto.Irreversibility`

| Lean Declaration | Kind | Paper Ref | Role / Notes |
|---|---|---|---|
| `ConstructorBasedIrreversible`, `ApproxConstructorMetrics`, `ApproxConstructorMetrics.relDet` | Definition | §1–2, eqs. (1)–(6) | `Possible T ∧ Impossible Tᵀ`, error `ε_N`, steadiness `S_N(n)`, relative deterioration `δ_N(n) = ε_N / S_N(n)`. |
| `homogenizerSingleUse`, `homogenizer_single_use_closed_form` | Definition + Proved theorem | §3, eqs. (8)–(10) | Single-use Bloch update `β_N = p^N β₀ + (1 - p^N) α₀` (`p = cos² η`). |
| `homogenizer_single_use_converges` | Proved theorem | §3, eq. (11) | For `0 ≤ p < 1`, `β_N → α₀` as `N → ∞` for both pure→mixed and mixed→pure. |
| `homogenizer_fixed_N_iterated_limit_diverges` | Proved theorem (Audit) | Audit of eqs. (7), (12), (13) | Proves that under `S_N(n) = s^n` (`0 < s < 1`, `ε > 0`), `ε / s^n → +∞` as `n → ∞` for every fixed `N`, documenting why the paper's iterated limit `lim_{N→∞} lim_{n→∞} δ_N(n) = 0` in eq. (12) fails as stated. |

- **Left out and why**: Optical experimental data/plots (Figs. 2–4); eqs. (12)–(13) as literally written are mathematically false for fixed `N` as `n → ∞` (audited honestly via `homogenizer_fixed_N_iterated_limit_diverges`).

---

### Paper 9: `2205.11310` — *The irreversibility cost of purifying Szilard's engine*
- **Module**: `ConstructorTheory/Marletto/SzilardErasure.lean`
- **Namespace**: `ConstructorTheory.Marletto.SzilardErasure`

| Lean Declaration | Kind | Paper Ref | Role / Notes |
|---|---|---|---|
| `ExactConstructorModel`, `sigmaN`, `sigmaPerf`, `IsConvexSet` | Definition | §1.2, eqs. (2)–(5) | Linear quantum-channel model of `Σ_T^(1)`, `Σ_T^(n)`, and `Σ_{C_T} = ⋂_n Σ_T^(n)`. |
| `sigmaN_antitone`, `sigmaN_convex`, `sigmaPerf_convex` | Proved theorem | §1.2 (Lemma 1, eq. (3)) | Nesting and convexity of `Σ_T^(n)` and `Σ_{C_T}`. |
| `cnotMat`, `cnotMat_unitary`, `kron2`, `trC`, `trS`, `pureZero`, `maxMixed`, `cnot_unitary_constructor_irreversibility` | Definition + Proved theorem | §1.2.2 (Thm 2) | Explicit `4×4` unitary CNOT witness proving `I/2 ∈ Σ_{C_T}(CNOT)` for `{|0⟩⟨0| → I/2}` while `Σ_{Tᵀ}^(1)(CNOT†) = ∅` for `{I/2 → |0⟩⟨0|}` over all trace-1 `2×2` constructor states. |
| `blochPM`, `alphaPM`, `betaPM`, `blochMP`, `alphaMP`, `betaMP`, `blochMP_eq_one_sub_blochPM` | Definition + Proved theorem | App. A, eqs. (18)–(27) | Exact coupled Bloch-vector recurrences for pure→mixed and mixed→pure homogenizers and complementarity `α̃ = 1 - α, β̃ = 1 - β`. |
| `bloch_duality_sum_one`, `bloch_duality_swap`, `erasure_diagonal_duality` | Proved theorem | App. B, eqs. (29), (33) | Exact dualities `α_b^a + β_a^b = 1` and `α_b^a = β̃_a^b, α̃_b^a = β_a^b` (proved by strong induction on `a + b`), plus diagonal audit of eq. (11). |
| `blochPM_single_use`, `one_sub_lt_sqrt_one_sub_sq`, `errPM1`, `errMP1`, `robPM1`, `robMP1`, `erasure_single_use_asymmetry` | Definition + Proved theorem | App. C, eqs. (39)–(47), Table 1 | Exact single-use (`n = 1`) strict asymmetry for all `N ≥ 1` and `p ∈ (0, 1)`: `ε_N^1 < ε̃_N^1`, `δ_N^1 > δ̃_N^1`, and `R_N^1 < R̃_N^1`. |

- **Left out and why**: Numerical surface plots (Figs. 5–10); eq. (11)'s claimed `lim_{n,N→∞} R_N^n = 0` at fixed `η` is false along the diagonal `n = N` (documented via `erasure_diagonal_duality`: `α_N^N + β_N^N = 1`).

---

### Paper 10: `2411.01285` — *On the Role of Locality in the Bose–Marletto–Vedral Effect*
- **Module**: `ConstructorTheory/Marletto/LocalityBMV.lean`
- **Namespace**: `ConstructorTheory.Marletto.LocalityBMV`

| Lean Declaration | Kind | Paper Ref | Role / Notes |
|---|---|---|---|
| `BipartiteTheory`, `SatisfiesCTLocality`, `SatisfiesNoSignalling`, `IsFaithfulObs`, `SatisfiesFactorMicrocausality` | Definition | §3, pp. 3–4, eqs. (5)–(6) | Formal locality hierarchy: Principle 1 (CT/Einstein locality), No-Signalling, faithful 1:1 representation, and factorized microcausality. |
| `ctLocality_implies_noSignalling`, `microcausality_implies_ctLocality`, `ctLocality_iff_noSignalling_of_faithful` | Proved theorem | §3, pp. 3–4 | Implication chain and equivalence under faithful (1:1) observable representation. |
| `noSignalling_not_implies_ctLocality` | Proved theorem | §3, p. 3 | Concrete finite hidden-variable countermodel separating No-Signalling from Principle 1. |
| `nonlocal_classical_mediator_countermodel` | Proved theorem | §2 & §4, pp. 2, 5–6 | Concrete 1-step non-local CNOT countermodel entangling `A, B` across a trivial 1-state mediator `M = Unit`, proving Principle 1 is essential to the GWT. |

- **Left out and why**: Lorentz-covariance / GR tensor-transformation formalism and QFT commutator algebra (§3, p. 4); temporal-locality conjecture (§5, p. 6).

---

### Paper 11: `2505.08692` — *Constructor theory of time*
- **Module**: `ConstructorTheory/Marletto/Time.lean`
- **Namespace**: `ConstructorTheory.Marletto.Time`

| Lean Declaration | Kind | Paper Ref | Role / Notes |
|---|---|---|---|
| `UniformlyPossible`, `PointwisePossible` | Definition | §3, eqs. (4)–(5) | Single uniform constructor vs. family-indexed constructors. |
| `IsolatedTheory`, `StaticAttr` | Hypothesis / Definition | §4, pp. 6–7 | Autonomous isolated evolution predicate and static attributes. |
| `NullConstructor`, `Timer`, `SameDuration`, `ShorterDuration`, `TimerFamily`, `IdenticalIsolationSynchrony`, `TimerDynamics` | Definition / Hypothesis | §5–7, eqs. (8)–(11) | Null constructors (`0, R, 1`), timers with halt flag, duration equivalence & order, synchrony, and timer-relative dynamics. |
| `uniform_implies_pointwise`, `pointwise_not_implies_uniform` | Proved theorem | §3, eqs. (4)–(6) | Uniform implies pointwise, with concrete `Bool` separation countermodel. |
| `null_task_possible_of_disjoint` | Proved theorem | §5, p. 7 | Under `SerialCompositionPrinciple`, disjoint `b, c` make `{a → b} ⊚ {c → d} = Task.empty S` possible. (Notes mismatch: `Task.empty S` is per-substrate, whereas D&M's null task has no substrate.) |
| `sameDuration_equivalence`, `shorterDuration_irrefl`, `shorterDuration_asymm` | Proved theorem | §6, eqs. (8)–(9) | `SameDuration` is an equivalence relation; `ShorterDuration` is irreflexive and asymmetric. |
| `identical_timers_synchrony` | Proved theorem | §6, p. 10 | Under `IdenticalIsolationSynchrony`, `(x, x) → (y₁, y₂)` is impossible for `y₁ ≠ y₂`. |
| `dynamics_rate_unique` | Proved theorem | §7, eqs. (10)–(11) | Uniqueness of the emergent timer-relative derivative `dv/dλ` as `Δλ → 0⁺`. |

- **Left out and why**: Deriving null-constructor existence from `Possible (Task.empty S)` (milestone 1's `Theory` does not embed constructors as substrates); Poincaré-recurrence approximate counter toy model (fn. 3).

---

### Paper 12: `2606.07352` — *Tests of constructor theory*
- **Module**: `ConstructorTheory/Marletto/TestsOfCT.lean`
- **Namespace**: `ConstructorTheory.Marletto.TestsOfCT`

| Lean Declaration | Kind | Paper Ref | Role / Notes |
|---|---|---|---|
| `V_T_submodule`, `IsConstructorInvariant`, `V_CT_submodule` | Definition + Proved closure | App. A.2, eqs. (4)–(6) | Proves `V_T` and `V_{C_T}` are complex linear subspaces (`Submodule ℂ H_C`) of `H_C`. |
| `V_CT_is_largest_invariant` | Proved theorem | App. A.2, p. 31 | For monotone output rule `OutSub`, `V_{C_T}` is itself constructor-invariant (largest invariant subspace). |
| `CaratheodoryUltimatePrinciple` | Hypothesis (`Prop`) | §4.3, p. 27 | Generalized Carathéodory principle on `[TopologicalSpace (Task S)]`. |
| `caratheodory_iff_interior_empty`, `caratheodory_iff_impossible_dense` | Proved theorem | §4.3, p. 27 | Equivalent to empty interior of possible tasks and density of impossible tasks. |
| `omnipotent_fails_caratheodory`, `vacuous_satisfies_caratheodory` | Proved theorem | §4.3 (consistency / separation) | `omnipotent` violates Carathéodory; vacuous theory satisfies it. |

- **Left out and why**: §§1–4.2 are a survey of prior papers already formalized in modules 1–11 above; §2.4's temporal witness cites Di Pietra & Marletto `2205.00198` (not in the candidate set).

---

## 3. Axiom Audit Summary (`#print axioms`)

Every main theorem across all 12 modules (89 `#print axioms` checks in total) was verified
during `lake build`. Every theorem depends **only** on a subset of Lean's standard
foundational axioms `{propext, Classical.choice, Quot.sound}` — **zero `sorryAx`, zero
custom `axiom`s, zero `Lean.ofReduceBool`**:

- **Zero-axiom (pure constructive) theorems**: `non_elementary_needs_non_generic`,
  `recipeTree_possible`, `appearanceOfDesign_additive`, `ctLocality_implies_noSignalling`,
  `microcausality_implies_ctLocality`, `ctLocality_iff_noSignalling_of_faithful`,
  `nonlocal_classical_mediator_countermodel`, `uniform_implies_pointwise`,
  `vacuous_satisfies_caratheodory`.
- **`[propext]` only**: `quantum_rv_dimension_bound`, `noSignalling_not_implies_ctLocality`,
  `pointwise_not_implies_uniform`.
- **`[propext, Quot.sound]` only**: `qubitRV_reproduces_with_heredity`,
  `isLike_implies_serialIsLike`, `serialIsLike_implies_isLike`, `isLike_refl_single`,
  `isLike_symm_single`.
- **`[propext, Classical.choice, Quot.sound]`**: the remaining 72 audited theorems (using
  standard Mathlib `Set`, `Real`, `Complex`, `Submodule`, `Matrix`, or `TopologicalSpace`
  libraries).
