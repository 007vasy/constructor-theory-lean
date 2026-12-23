# Critical Adversarial Review of PR #12 (`127677c`): Chiara Marletto Constructor Theory Lean 4 Formalization

- **Repository reviewed:** `007vasy/constructor-theory-lean` (`main`, merge commit `127677c`, PR #12)
- **Scope:** All 12 modules under `ConstructorTheory/Marletto/*.lean`, `docs/marletto-papers/MAPPING.md`, core library consistency (`ConstructorTheory/Basic.lean`, `Algebra.lean`, `Possibility.lean`, `Models.lean`, `FormalisationGap.lean`, `CTRestatement.lean`, `ClosingTheGap.lean`), and all 14 source papers in `/workspace/ct-marletto/papers/`.
- **Build & Axiom Verification:** `lake build` succeeds cleanly (4952 jobs, exit code 0, zero errors, zero warnings, zero `sorry`, zero `admit`, zero custom `axiom` declarations, zero `native_decide`). All 89 `#print axioms` checks depend only on Lean's standard axioms `{propext, Classical.choice, Quot.sound}`.

---

## Executive Verdict

**Verdict: REJECT / MAJOR REWORK REQUIRED.**

Although the codebase compiles cleanly with zero `sorry`s and standard axioms only, clean compilation masks **catastrophic foundational soundness bugs** and **pervasive circularity / trivialization** across most of the 12 modules:

1. **A single foundational definition bug in `Information.lean:80` (`PossibleWithSideEffects`) collapses the entire CTI core to `False` / vacuity.** Because `Task.parallel` with `Task.empty E` equals `Task.empty (S × E)` (`Algebra.lean:79`), `PossibleWithSideEffects Θ A` holds for **every task `A`** whenever any constructor exists on `(S × E)`. Machine-verified in Lean 4 (with zero extra assumptions on `Θ`):
   - `IsInfoVar Θ X → ∀ x y : Attribute S, Dist Θ x y`;
   - `IsInfoMedium Θ S → DistDisjoint Θ → IsEmpty S`;
   - `exists_not_dist_of_superinfo`, `sharpness_undetectable`, and `no_cloning_superinfo` have **unconditionally inconsistent hypotheses**;
   - `HybridCoupling` (`QuantiseEverything.lean`), `EntanglementWitnessSetup` (`WitnessBeyondQT.lean`), and `NonClassical` (`WitnessBeyondQT.lean`) are **unconditionally uninhabited (`IsEmpty`)**, rendering every theorem in Papers 5 and 6 vacuously true.
2. **Additional machine-verified inconsistencies / unsound principles:**
   - `AsymptoticDistPrinciple` (`WorkExtraction.lean:212`) omits `.Nonempty` and is **logically inconsistent** with `DistDisjoint Θ ∧ StabilizationPossible Θ` (setting `w₀ = p₁ = p₂ = ∅` yields `Dist Θ {true} {true}`).
   - `ConditionalComposition` (`Thermodynamics.lean:417`) omits output distinguishability and implies **side-effect-free 2-to-1 erasure** in unitary quantum theory.
   - `XPredictor` (`Probability.lean:92`) is **empty even in classical physics** when `supportVar Θ X y = ∅`, so `superinfo_unpredictability` proves "unpredictability" for a classical 3-state trit (`Fin 3`).
   - `IdenticalIsolationSynchrony` (`Time.lean:224`) asserts `(x, x) → (y₁, y₂) ⟹ y₁ = y₂`, which is **false for overlapping attributes** (`y₁ = {s}, y₂ = {s, s'}`).
   - `IsFaithfulObs` (`LocalityBMV.lean:74`) misreads Raymond-Robichaud's "1:1 (reversible) dynamics" as `Function.Injective obsB`, which is **false in quantum theory** (distinct Bell states share `ρ_B = I/2`).
3. **Pervasive circularity ("conclusion-in-structure") and missing paper proofs:** Across `Information.lean` (§6 Fig. 1, Thms 8.6, 8.7, 8.9), `Probability.lean` (all except `born_rule_equal_two`), `Thermodynamics.lean` (`isLike_trichotomy`, `energy_bounded_of_conservation`), `QuantiseEverything.lean`, `WitnessBeyondQT.lean`, `WorkExtraction.lean` (`hLiftStep`, `DeterministicWorkExtraction`, `appendix_C_orthogonality`), `LocalityBMV.lean`, and `Time.lean` (`sameDuration_equivalence`, `shorterDuration_asymm`, `identical_timers_synchrony`, `dynamics_rate_unique`), the actual tasks, measurers, or derivations from the papers are omitted and their conclusions are baked straight into `structure` fields or hypotheses.
4. **What genuinely checks out:** A real core of solid, non-trivial Lean proofs *does* exist — notably `SzilardErasure.lean`'s CNOT `4×4` unitary irreversibility proof, exact Bloch recurrences, duality identities (`bloch_duality_sum_one`, `bloch_duality_swap`), and finite-`N` single-use asymmetry (`erasure_single_use_asymmetry`); `Life.lean`'s `quantum_rv_orthogonality_forced`; `Thermodynamics.lean`'s `isLike_implies_serialIsLike`, `serialIsLike_implies_isLike`, `entropy_refines_impotence`, and `kelvin_second_law` (once `ConditionalComposition` is fixed); `WorkExtraction.lean`'s `work_two_step_cycle` (though currently orphaned); `Probability.lean`'s `born_rule_equal_two`; `Time.lean`'s `pointwise_not_implies_uniform` and `null_task_possible_of_disjoint`; `Information.lean`'s Galois-closure `bar`/`doubleBar` lemmas (`tripleBar_eq_bar`, `boolean_distinguishable`, `boolean_maximal`, modulo the `PossibleWithSideEffects` fix); and `TestsOfCT.lean`'s `V_T_submodule` and topology equivalences.

---

## 1. Per-Paper Audit of Main Theorems & Definitions (Focus 1)

### Paper 1: `1405.5563` — *Constructor Theory of Information* (`ConstructorTheory/Marletto/Information.lean`)

**Checks out briefly:** Once `PossibleWithSideEffects` and `Dist`/`IsDistinguishable` are repaired, the Galois-closure algebra of `bar`/`doubleBar` (`bar_antitone`, `boolean_distinguishable`, `subset_doubleBar`, `tripleBar_eq_bar`, `boolean_disjoint`, `boolean_maximal`), `Dist.symm`, `infoVar_nonperturbing_measurable`, `exists_not_dist_of_superinfo`, `sharpness_undetectable`, and `unpredictability_no_sharp_output` have clean, faithful proof skeletons. `MAPPING.md:63` is also **correct** that `1405.5563` §6 p. 15 mistakenly cites Principle IV where Principle V is required to prove `x ⊥ x̄`.

- **[CRITICAL] `PossibleWithSideEffects` collapses to `True` (`Information.lean:80-81`; `1405.5563` §2 p. 9, §6 p. 13)**
  - **Issue:** Defined as `∃ (E : Substrate) (T : Task E), Θ.Possible (A ⊗ T)`. By `Algebra.lean:79` (`parallel_empty_right`), `A ⊗ Task.empty E = Task.empty (S × E)`. Whenever `Nonempty (Θ.Constructor (S × E))`, `Possible.empty_of_nonempty` (`Possibility.lean:84`) makes `PossibleWithSideEffects Θ A` true for **every** `A : Task S`, even in `inert`! Worse, because `IsInfoVar Θ X` unpacks `IsClonable Θ X` which unpacks a constructor `C : Θ.Constructor ((S × S) × E)`, we machine-verified in Lean 4 (with **zero** extra hypotheses on `Θ`):
    1. `IsInfoVar Θ X → ∀ x y : Attribute S, Dist Θ x y`;
    2. `IsInfoMedium Θ S → DistDisjoint Θ → IsEmpty S`;
    3. `InputShrinkDist Θ → PrincipleV_StatewiseDist Θ → PrincipleIV_PairwiseDist Θ → InfoVarOfDistinguishable Θ → IsSuperinfoMedium Θ M S → False`.
  - This renders `exists_not_dist_of_superinfo`, `sharpness_undetectable`, `no_cloning_superinfo`, `support_nontrivial` (when `X` is an info var or via `DistDisjoint`), `doubleBar_empty` (on nonempty `S`), `measurement_perturbation`, and **all** theorems in `QuantiseEverything.lean` and `WitnessBeyondQT.lean` vacuously true. Even requiring `T.pairs.Nonempty` is insufficient because `T = singleTask ∅ ∅` collapses `A ⊗ T` to `singleTask ∅ ∅`.
  - **Fix:** Match `1405.5563` §6 p. 13 (`(∃ h) (A ⊗ {g → h})✓`): define `PossibleWithSideEffects Θ A := ∃ (E : Substrate) (g h : Attribute E), g.Nonempty ∧ h.Nonempty ∧ Θ.Possible (A ⊗ singleTask g h)` (ideally with a `GenericResource` predicate on `g`), and add a concrete non-vacuous model test (e.g., on `functional` and a qubit isometric model) proving `DistDisjoint Θ`, `IsInfoMedium Θ S`, and `IsSuperinfoMedium Θ M S` are jointly satisfiable.

- **[CRITICAL] `MeasurementConsistency` hard-codes the conclusion of §6 Fig. 1 (`Information.lean:368-376, 389-409`; `1405.5563` §6 pp. 16–18, Fig. 1)**
  - **Issue:** Principle VIII states only that if *one* measurer of `X` produces a sharp output on `{a} ⊆ X̄̄`, then *all* measurers of `X` do. The equivalence `(sharp output 'x' on {a} ⊆ X̄̄) ↔ {a} ⊆ x̄̄` is the main theorem proved on pp. 16–17 using the Fig. 1 hierarchy of measurers of `X`, `X' = {x, χ - x}`, `{x, x̄}`, and `{x̄̄, x̄}`. Lean instead puts `sharp_iff_doubleBar` directly into `MeasurementConsistency` as an axiom, disconnects `GivesSharpOut` from `measureTask`/`Θ.Constructor`, and reduces `observable_iff_doubleBar_eq` to rewriting the axiom. `MAPPING.md:64` misleads by attributing Fig. 1 to `observable_iff_doubleBar_eq`.
  - **Fix:** Define `Measurer Θ X C` via `Θ.Performs C (measureTask X ...)`, state Principle VIII as measurer agreement, and prove `sharp_iff_doubleBar` via the Fig. 1 coarsening/refinement chain.

- **[CRITICAL] Missing `support_sub_doubleBar` promised in docstring (`Information.lean:35, 556-581, 603-624`; `1405.5563` §8.5 p. 23)**
  - **Issue:** Module docstring line 35 lists `support_sub_doubleBar` under Theorem 8.5, but **no such theorem exists**. Instead, `hy_supp : y ⊆ doubleBar Θ (unionAttr (supportVar Θ X y))` — the centerpiece deduction of §8.5 p. 23 — is assumed as a hypothesis in both `support_nontrivial` (`L561`) and `consecutive_measurements_consistent` (`L609`).
  - **Fix:** Prove `support_sub_doubleBar` from `IsMaximalVar Θ X`, `IsObservable Θ M X`, and Principle VIII, and remove `hy_supp` from `support_nontrivial` and `consecutive_measurements_consistent`.

- **[CRITICAL] `measurement_perturbation` (Thm 8.6) is circular and weakened (`Information.lean:277-286, 585-599`; `1405.5563` §8.6 p. 25, eq. (6))**
  - **Issue:** `PrincipleIX_RepeatedMeasImpliesDist` literally states the contrapositive of Theorem 8.6 as an axiom, reducing the proof to 1 line (`exact hx.2 (hIX ...)`). Worse, it **assumes `hdisj : Disjoint k (ψ x)`**, whereas `1405.5563` eq. (6) holds *"for all `x₀` and `k`"* and **proves** `k ∩ 'x' = ∅` from `X_y` being an observable and `y ∩ x = ∅`. It also omits the "irreducible" corollary.
  - **Fix:** Derive `Disjoint k (ψ x)` from `IsObservable` + `Disjoint x y` + measurement semantics, and derive the impossibility from a general Principle IX rather than a task-specific contrapositive axiom.

- **[CRITICAL] `consecutive_measurements_consistent` (Thm 8.7) models no consecutive measurements (`Information.lean:603-624`; `1405.5563` §8.7 pp. 25–26, eqs. (7)–(8))**
  - **Issue:** Only wraps `M.sharp_iff_doubleBar` + `subset_doubleBar` on `{doubleBar u, bar u}`. There are no two measurements, no media `M, M', R`, no eqs. (7)–(8), and no verifier `N`. Note: `MAPPING.md:76` is **correct** that `1405.5563` eq. (7) has a genuine bug when `|X - X_y| = 1` (no fixed-point-free permutation exists), but `MAPPING.md`'s claim that Lean *"avoided [this] by formulating the verifier directly as a measurer"* is false — no verifier is formulated at all.
  - **Fix:** Construct the composite task `N` of two consecutive non-perturbing `X`-measurements + an equality comparator (checking `v = w' ∧ v ∈ X_y` directly to avoid `|X - X_y| = 1`), prove `N` measures `{doubleBar u, bar u}`, and apply Principle VIII.

- **[CRITICAL] `locally_inaccessible_info` (Thm 8.9) is a 4-line propositional tautology (`Information.lean:644-655`; `1405.5563` §8.9 pp. 27–29, eqs. (9)–(10))**
  - **Issue:** Literally proves `¬P → ¬Q → (A → P) → (B → Q) → G → G ∧ ¬(A ∨ B)`, returning its own hypothesis `hGlobal` untouched. Neither CNOT `T` (eq. (9)), `T'` (eq. (10)), coherence (`(T ∪ T')✓ ∧ (T ∪ T')ᵀ✓`), Principle II decomposition `ψ₁ = (a₁, b₁)`, nor `IsSuperinfoMedium` appears anywhere in the theorem.
  - **Fix:** Define coherence (`CoherentOn`), construct `T` and `T'` from a superinformation medium, and derive `hGlobal`, `hpull₀`, and `hpull₁` from `(T ∪ T')ᵀ✓` and Principle II.

- **[MAJOR] `IsDistinguishable` & `Dist` allow empty remainders and conflate eq. (4) with eq. (5) (`Information.lean:154-166`; `1405.5563` §5 p. 11)**
  - **Issue:** Neither `rem x` nor `r₁, r₂` is required to be nonempty; setting `r₁ = r₂ = ∅` collapses both output attributes to `∅ ×ˢ ψᵢ = ∅`, breaking distinguishability. Also conflates destructive distinguishability (eq. (4)) with measurability (eq. (5)).
  - **Fix:** Require `(rem x).Nonempty` and `r₁.Nonempty, r₂.Nonempty` (and separate eq. (4) `IsDistinguishable` from eq. (5) `IsMeasurable`).

- **[MAJOR] `PrincipleII_Locality`, `PrincipleIII_Interoperability`, `InfoVarOfDistinguishable`, `PrincipleIX_CloneImpliesDist`, `no_joint_sharpness` (`Information.lean:236-271, 490-519`; `1405.5563` §§2, 6, 8.1–8.4)**
  - **Issue:** `PrincipleII_Locality` (`Possible A → Possible (A ⊗ singleTask y y)`) does not capture Einstein/CT locality (ordered-pair states where operations on `S₁` leave `S₂` unchanged) and is unused. `PrincipleIII_Interoperability` is unused. `InfoVarOfDistinguishable` bypasses §8.1's constructive proof from Principles III, VI, VII (and omits preparability). `PrincipleIX_CloneImpliesDist` bakes in Theorem 8.3's core implication. `no_joint_sharpness` (`L514`) is pure set disjointness, mentioning neither `Theory`, preparation, nor joint measurement.
  - **Fix:** Formalize Principle II at the state/attribute level, derive §8.1 from Principles III + VI + VII (for finite/preparable variables), and connect `no_joint_sharpness` to impossibility of simultaneous preparation/measurement.

- **[MINOR] Fabricated labels & inaccurate docstring (`Information.lean:23`, `MAPPING.md:62-76`)**
  - **Issue:** `1405.5563` has no numbered "Theorems 8.1–8.9" (only section numbers §8.1–§8.9); module docstring L23 claims "Principles I–IX" though I, VI, VII are omitted; §8.8 is omitted without note in `MAPPING.md`.
  - **Fix:** Replace "Theorem 8.k" with "§8.k" and align docstrings with what is actually formalized.

---

### Paper 2: `1407.0681` — *Constructor Theory of Life* (`ConstructorTheory/Marletto/Life.lean`)

**Checks out briefly:** `quantum_rv_orthogonality_forced` (`L198-226`) is a genuinely faithful, non-trivial inner-product-space proof of the orthogonality consequence of eq. (4) (note: eq. (4) and this argument are on **p. 23** of `1407.0681v2`, not p. 24 as cited in `Life.lean:33, 190` and `MAPPING.md:94`). `MAPPING.md:96`'s observation of the shadowed index typo in `U_s = ∑_s V_s ⊗ B_s + ...` on p. 25 of `1407.0681v2` is also **verified true**.

- **[MAJOR] `NoDesignLaws` & `non_elementary_needs_non_generic` miss Bullet 2 and the thesis of §3.1 (`Life.lean:73-89`; `1407.0681` §2 p. 8, §3.1 pp. 12–14)**
  - **Issue:** `1407.0681` §2 p. 8 states two unnumbered no-design conditions (not labelled "ND1–ND2"): (1) generic resources perform only elementary tasks to finite accuracy, and (2) generic resources acting on generic resources cannot **produce** an accurate constructor for a non-elementary task. `NoDesignLaws` drops finite accuracy and Bullet 2 completely, reducing `non_elementary_needs_non_generic` ("Claim 3.1a", fabricated label) to a 2-line contrapositive while omitting §3.1's entire necessity argument (wear-out + no infinite regress + digital error correction ⇒ replicator).
  - **Fix:** Add Bullet 2 (`generic_cannot_build_non_elementary`) to `NoDesignLaws`, and either formalize the wear-out/hierarchical-recipe necessity argument or clearly document that only sufficiency/contrapositive skeletons are formalized.

- **[MAJOR] Unused and weakened core definitions (`Life.lean:58-65, 97-101`; `1407.0681` §2 eqs. (1)–(2), §2.1 p. 11)**
  - **Issue:** `replicationTask`, `selfReproTask`, and `ProgrammableConstructor` are **100% unused** anywhere in the repo. Moreover, `selfReproTask N selfAttr := singleTask N selfAttr` drops both the self-acting constructor requirement (`N =(S)=> (S, W)`, eq. (2)) and waste `W`; `ProgrammableConstructor.executes : ∀ p ∈ recipes, Θ.Possible (repertoire p)` allows a *different* constructor per recipe `p` instead of a **single** programmable vehicle constructor `V`.
  - **Fix:** Require a single uniform vehicle constructor in `ProgrammableConstructor`, connect `selfReproTask` and `replicationTask` to `ReplicatorVehicle`, and remove dead definitions.

- **[MAJOR] `RecipeTree`, `appearanceOfDesign_additive`, and `replicator_vehicle_self_reproduction` trivialized (`Life.lean:105-186`; `1407.0681` §3.1–3.2 pp. 12–17, eq. (3))**
  - **Issue:** `appearanceOfDesign_additive` (`L137-141`) is literally `rfl` (definitional equality on `+` over an opaque `isFineTuned : Task S → Bool`, double-counting repeated leaves). `replicator_vehicle_self_reproduction` ("Claim 3.2", fabricated label) is a 4-line `hSerial` composition that **never uses `RV.recipes_info` (`L154`)**, does not enforce that the parent acts as constructor, and omits §3.2's necessity thesis.
  - **Fix:** Connect `RecipeTree` to `NoDesignLaws.Elementary` and `ProgrammableConstructor`; avoid presenting `rfl` as an audited theorem; note clearly that `replicator_vehicle_self_reproduction` proves only serial composability of the two phases (sufficiency), not necessity.

- **[MAJOR] `quantum_rv_dimension_bound` adds unstated hypotheses (`Life.lean:233-244`; `1407.0681` §4.2 p. 24)**
  - **Issue:** Adds `h1 : hNr ≤ hR` and `h2 : hNv ≤ hVs'` not stated in `1407.0681` p. 24 (which only assumes `h_Nr, h_Nv ≪ d_r, d_v` and relies on `w` being large or `h_N = 1` when `w = 0`), turning it into a 4-line `Nat` inequality disconnected from Hilbert spaces.
  - **Fix:** Document the extra hypotheses `h1, h2` explicitly in both docstring and `MAPPING.md:95` (noting that `w = 0` in the paper actually needs `hNr * hNv ≤ hR * hVs'`).

- **[MAJOR] Explicit qubit model drops vehicle/recipe conditioning (`Life.lean:267-301`; `1407.0681` §4.2 pp. 24–25)**
  - **Issue:** `qubitCopy` and `qubitBuild` act unconditionally on classical Boolean tuples without conditioning on `pv ∈ ValidVehicle` or `pr ∈ ValidRecipe` (omitting `W_c, W_b, W̃_b` and the orthogonality conditions `R̂_s N̂_r = 0, V̂_s N̂_v = 0` of pp. 24–25). Thus blank raw material `(0^r, 0^v)` unconditionally copies and builds `build (0^r)`, violating the no-design requirement!
  - **Fix:** Introduce `ValidRecipe, ValidVehicle` disjoint from `0^r, 0^v`, condition `qubitCopy` on `pv ∈ ValidVehicle` and `qubitBuild` on `pr ∈ ValidRecipe ∧ pv ∈ ValidVehicle` (identity outside), and lift to permutation unitaries on `ℂ^(...)`.

- **[MINOR] Wrong page citation and ghost docstring name (`Life.lean:33, 36, 190`; `MAPPING.md:94`)**
  - **Issue:** `quantum_rv_orthogonality_forced` cites p. 24 instead of **p. 23**; `Life.lean:36` cites nonexistent `qubitRV_involution` (actual names: `qubitCopy_involutive`, `qubitBuild_involutive`).
  - **Fix:** Correct page citation to p. 23 and update docstring name.

---

### Paper 3: `1507.03287` — *Constructor Theory of Probability* (`ConstructorTheory/Marletto/Probability.lean`)

**Checks out briefly:** `born_rule_equal_two` (`L223-236`) faithfully reproduces the core Deutsch–Marletto algebraic trick of §7.3 eqs. (17)–(18) (shifting by `-(x true + x false)` + reflection + swap invariance).

- **[CRITICAL] `XPredictor` & `superinfo_unpredictability` are circular and prove "unpredictability" for classical systems! (`Probability.lean:92-135`; `1507.03287` §4 pp. 20–22, Fig. 3)**
  - **Issue:** `XPredictor` omits the comparer `C_{'X'}` (eq. (4)) and predictor network (Fig. 3), leaves `M` and `b_y` unused, and bakes in `sharp_match`, `yes_forces_subset`, and `disj_from_all_contradiction` as structure fields. Worse, `superinfo_unpredictability` requires **only** `∀ x ∈ X, Disjoint x y` and `y.Nonempty` (no `IsObservable`, no `IsSuperinfoMedium`, no `y ⊆ doubleBar (unionAttr (supportVar Θ X y))`). We machine-verified in Lean 4 that `IsEmpty (XPredictor Θ M (Q := Bool) {{0}, {1}} {2})` holds on a purely **classical** 3-state trit `Fin 3` (where `supportVar Θ X y = ∅`, vacuously firing `disj_from_all_contradiction`)!
  - **Fix:** Model the comparer `C_{'X'}` explicitly, require `IsObservable Θ M X` and `y ⊆ doubleBar Θ (unionAttr (supportVar Θ X y))` (forcing `supportVar` nontrivial), and derive Case 1 and Case 2 rather than baking them into `XPredictor`.

- **[CRITICAL] `post_measurement_not_sharp` & `post_measurement_not_dist` ("Theorem 1") omit `b_y` / circularize §3 (`Probability.lean:62-83`; `1507.03287` §3 pp. 18–19)**
  - **Issue:** `post_measurement_not_sharp` docstring claims it concerns post-measurement target `b_y`, but **neither `b_y` nor `Q` appears in the theorem** (it only re-proves `unpredictability_no_sharp_output` on `y`). `post_measurement_not_dist` is 1-line modus tollens assuming `hCompose : Dist Θ b_y out_x → Dist Θ x y` (which is the actual content of §3 item 3(ii)). Item 3(iii), `a_y`, and `[a_y]_X, [b_y]_{'X'}` are missing; `GeneralizedMixture` (`L55-57`) is **completely unused**.
  - **Fix:** Model the `X`-measurer mapping `(y, q₀) → (a_y, b_y)`, derive `hCompose` by serial composition, prove §3 items 3(i)–(iii), and prove `GeneralizedMixture Θ ('X'_y) b_y`.

- **[CRITICAL] `XPartitionOfUnity.perm_equivariant` is redundant with `sum_one`; `equal_weight_half_of_R1_R2` is trivial (`Probability.lean:142-172`; `1507.03287` §5–6 pp. 26–32, Table 1)**
  - **Issue:** `perm_equivariant` (`L148-149`) asserts `(∀ i, weight z' i = weight z (π i)) → ∑ i, weight z' i = 1`, whose conclusion is **already `sum_one z'`**! It says nothing about physical permutation equivariance `weight (Π(z)) i = weight z (π i)`. `equal_weight_half_of_R1_R2` assumes both `hSupp` (conclusion of R1) and `hSwap` (conclusion of R2 + equivariance), reducing "Theorem 3" to `a + a = 1 → a = 1/2`. Conditions T1, T2, R1–R4 (Table 1, p. 32) are not formalized at all.
  - **Fix:** Add physical permutation action on attributes to `XPartitionOfUnity`, state true equivariance `weight (act π z) i = weight z (π i)`, and formalize Table 1 (T1, T2, R1–R4).

- **[CRITICAL] `GameValuation.val_relabel_eq` is literally `funext`; `val_reflection` & `val_zero_of_reflection_invariant` are 1-line `linarith` (`Probability.lean:182-216`; `1507.03287` §7.1–7.2 eqs. (9)–(15))**
  - **Issue:** `val_relabel_eq` (`L189-190`) states `(∀ i, x₁ i = x₂ i) → val z x₁ = val z x₂` — provable for **every** Lean function by `funext`! It is NOT P4a (`V(Π z, x) = V(z, x ∘ π)`, eq. (9)). Both `val_const` and `val_relabel_eq` are unused in all theorems taking `GameValuation`. `val_reflection` (`L202`: `a + b = 0 → a = -b`) and `val_zero_of_reflection_invariant` (`L210`: `a = -b → a = b → b = 0`) are 1-line `linarith` tautologies completely bypassing R3 + R4 + P4b + P4c + P5 (eqs. (10)–(14)).
  - **Fix:** Equip `GameValuation` with composite states (`State × State`), permutation action, P4a (`V(Π z, x) = V(z, x ∘ π)`), P4b (composite-substrate additivity), P4c (substitutability), and P5 (equal-value property), and actually derive P6 (`val_reflection`) from them.

- **[CRITICAL] `born_rule_equal_n`, `born_rule_rational_two`, `born_rule_rational_general` bypass the paper's proofs (`Probability.lean:245-356`; `1507.03287` §7.3 & App., eqs. (16), (19)–(21))**
  - **Issue:**
    1. `born_rule_equal_n` (`L245`) assumes **pointwise single-substrate additivity** `V (f + g) = V f + V g` (falsely labelled "P3/P4b"), which is essentially assuming linearity of expectation! In `1507.03287` App. p. 47 and Deutsch (1999), P3/P4b is additivity on *two independent substrates* `S_a ⊕ S_b`, and eq. (19) is proved from `n = 2`, P5, and reflection/shift.
    2. `born_rule_rational_two` (`L287`) takes a bare `V_y : ℝ` and **assumes** `hComp : V_y = (∑ k, ((if k < m then x₁ else x₂) + o k)) / n` — it never uses `GameValuation`, P3, P4c, P5, or eq. (15).
    3. `born_rule_rational_general` (`L343`) is purely `(∑ k, x (assign k)) / n = ∑ j, (c j / n) * x j` (`Finset.sum_fiberwise / n`) — it never mentions any valuation, game, or `XPartitionOfUnity`!
  - **Fix:** Derive `born_rule_equal_n` from composite-game additivity + P5 + `born_rule_equal_two` (Deutsch's dyadic/general-$n$ construction), and derive `born_rule_rational_two`/`general` inside `GameValuation` from P4b, P4c, P5, P6, and `born_rule_equal_n`.

- **[MINOR] Fabricated theorem labels (`Probability.lean:176`; `MAPPING.md:112-119`)**
  - **Issue:** `1507.03287` has no numbered theorems; `Probability.lean:176` even cites "Theorems 4–5" when no "Theorem 4" exists in either the paper or the Lean file.
  - **Fix:** Replace with exact section/equation citations.

---

### Paper 4: `1608.02625` — *Constructor Theory of Thermodynamics* (`ConstructorTheory/Marletto/Thermodynamics.lean`)

**Checks out briefly:** `isLike_implies_serialIsLike`, `serialIsLike_implies_isLike`, `isLike_refl_single`, `isLike_symm_single` (for same-substrate tasks), `entropy_refines_impotence` (`L380-392`), `no_joint_engine_refrigerator` (`L341-350`), and `first_law_energy_balance` (`L519-527`) are clean and faithful. Moreover, `kelvin_second_law`'s shortcut exposes a genuine implicit assumption on p. 37 of `1608.02625` (combining separate possibilities to contradict Heat Condition 4 requires conditional composition), and `MAPPING.md:158-159` correctly identifies two real typos in `1608.02625` (missing `i ≠ j` in Work Condition 1 on p. 27, and `x₀ ∈ {w, w'} ⊆ W⁽¹⁾` instead of `W⁽²⁾` on p. 32 — though neither is actually formalized in Lean).

- **[CRITICAL] `ConditionalComposition` is physically UNSOUND (`Thermodynamics.lean:417-422`; `1608.02625` §6 p. 37)**
  - **Issue:** Asserts that `Dist Θ a₁ a₂` + `Possible {(a₁, c) → (b₁, d₁)}` + `Possible {(a₂, c) → (b₂, d₂)}` implies `Possible {((a₁, c), (b₁, d₁)), ((a₂, c), (b₂, d₂))}` **without side-effects** and **without output distinguishability**. We machine-verified (`cond_comp_implies_erasure`) that setting `b₁ = b₂ = b, d₁ = d₂ = c` produces **side-effect-free 2-to-1 erasure** from two unitarily possible tasks (`I` and `X ⊗ I`), violating unitarity!
  - **Fix:** Require `Dist Θ b₁ b₂` (or `Dist Θ (b₁ ×ˢ d₁) (b₂ ×ˢ d₂)`), which allows uncomputing the measurement record cleanly. In `kelvin_second_law` (`L509`), `b₁ = W.wZero` and `b₂ = W.wPlus` already satisfy `W.dist_plus_zero.symm`, so the proof still succeeds!

- **[CRITICAL] `WorkPair` is strictly too weak — admits entropic non-work attributes (`Thermodynamics.lean:276-285, 290-309, 373-376`; `1608.02625` §5 pp. 27–30)**
  - **Issue:** `WorkPair` only requires `U w₁ ≠ U w₂`, `swap_fwd : Possible {(w₁, w₂) → (w₂, w₁)}`, `swap_bwd`, and `Dist Θ w₁ w₂`. Under `SwapPossible Θ` (assumed in the same file!), `swap_fwd` and `swap_bwd` hold for **every** pair of attributes! Thus any distinguishable pair with `U w₁ ≠ U w₂` — including the exact counterexample `{(U₊, Σ₊), (U₀, Σ₀), (U₋, Σ₋)}` that `1608.02625` §5 pp. 28–30 introduced **Work Condition 2c** to exclude — qualifies as a `WorkPair`. This contaminates `AdiabaticallyPossible` and makes `entropy_zero_on_work` force `ΔS = 0` on non-work attributes.
  - **Fix:** Define `WorkPair` as an adjacent pair extracted from a genuine work medium (`WorkTriple` upgraded with Condition 2c / `IsWorkVar`).

- **[CRITICAL] `isLike_trichotomy` is a propositional tautology that never mentions `IsLike` (`Thermodynamics.lean:206-214`; `1608.02625` §4 pp. 23–24, Fig. 2)**
  - **Issue:** Proves `(P ∧ Q) ∨ (¬P ∧ ¬Q) ∨ ((P ∧ ¬Q) ∨ (¬P ∧ Q))` via `by_cases` without mentioning `IsLike`! Paper §4 pp. 23–24 proves a structural theorem on **`IsLike` equivalence classes**: all tasks in a class share the same `(Possible, Possibleᵀ)` type, and the reversible class (`A✓ ∧ Aᵀ✓`) is unique.
  - **Fix:** Prove `IsLike Θ A B → (Possible A ↔ Possible B) ∧ (Possible Aᵀ ↔ Possible Bᵀ)` and that any two reversible tasks satisfy `IsLike Θ A B`.

- **[CRITICAL] `energy_bounded_of_conservation` is vacuous modus ponens (`Thermodynamics.lean:238-250`; `1608.02625` §4 pp. 25–26)**
  - **Issue:** The proof (`rintro ⟨_, _, _, hUnbounded_gives_constructor, hSteps⟩`) **ignores `E`, `e`, and the energy-ladder condition entirely** — it is literally `¬Q → ¬∃ P, (P → Q) ∧ P` and proves nothing about `C.U` being bounded above/below.
  - **Fix:** State the unbounded-reservoir-as-constructor principle cleanly as an external hypothesis (`UnboundedLadderImpliesConstructor`), and derive from it that no infinite `δ`-step ladder exists in `C.U` (yielding upper/lower bounds on reachable energies).

- **[MAJOR] Missing declarations promised in module docstring (`Thermodynamics.lean:19-39`; `1608.02625` §§4–7)**
  - **Issue:** Docstring lists `isLike_equivalence`, `isLike_iff_serialIsLike`, First Law (Bold I, eq. (4)), Theorem 4 (work-variable distinguishability), `QuasiHeatMedium`, `HeatMedium` (Conditions 1–4), and Second Law (Bold II) — **none of them exist**. Transitivity of `IsLike` is unproved; Theorem 4 is baked into `WorkTriple`/`WorkPair` fields (`L270-272, 285`); `kelvin_second_law` docstring (`L37-39`) claims to cover all 4 cases a/b/c/d when it actually takes a shortcut bypassing §7's case split; `WorkTriple` omits disjointness/nonemptiness and Condition 2c; `CTEntropy` bakes in `delta_zero_iff`, making `entropy_nonzero_of_adiabatic_irreversible` omit `AdiabaticallyPossible {x → y}`.
  - **Fix:** Either formalize the missing definitions/proofs or update the module docstring and `MAPPING.md` honestly (including removing the false claim in `MAPPING.md:158-159` that First Law eq. (4) and Work Condition 1 typos were "fixed" in Lean, and correcting the reversed phrasing "`x₀ ∈ W⁽²⁾` typo").

- **[MINOR] Fabricated theorem numbers & dead code (`Thermodynamics.lean:355`, `MAPPING.md:142-154`)**
  - **Issue:** `1608.02625` has zero numbered theorems ("Theorem 2a–9" are invented); `AdiabaticIsLike` (`L355`) is dead code.
  - **Fix:** Replace fabricated numbers with section/page citations and connect `AdiabaticIsLike` to `CTEntropy` or remove it.

---

### Paper 5: `1703.04325` — *Why We Need to Quantise Everything, Including Gravity* (`ConstructorTheory/Marletto/QuantiseEverything.lean`)

- **[CRITICAL] Extreme circularity + unconditionally empty `HybridCoupling` (`QuantiseEverything.lean:67-190`; `1703.04325` pp. 3–4, eq. (4), Fig. 1)**
  - **Issue:**
    1. Because of `Information.lean`'s `PossibleWithSideEffects` bug, we machine-verified `IsEmpty (HybridCoupling Θ M S_Q S_C)` unconditionally — **all 3 theorems in the file are vacuously true**.
    2. Even after fixing `PossibleWithSideEffects`, **zero tasks or measurers exist in the file**: `M_Z`, `M_T`, eq. (4), `p₊, p₋`, `M_T ∘ M_Z`, `Task`, and `Θ.Possible` are completely absent (contrary to docstring L25–28, L52–66 and `MAPPING.md:185`). Instead, `HybridCoupling` bakes in `r₁, r₂`, `sharpness_pullback` (Step 5.1's contrapositive), `dist_pullback` (Step 5.2's contrapositive), and `R_info_obs : IsInfoObservable Θ M {r₁, r₂}` (**Step 6's conclusion!**). `Z_obs` and `X_obs` are completely unused.
  - **Fix:** Formalize `M_Z` and `M_T` (eq. (4)) as actual `Task (S_Q × S_C)` values, compose `M_Z ⊚ M_T`, and derive `dist_pullback`, `sharpness_pullback`, and `IsInfoVar Θ {r₁, r₂}` from the distinguishing-measurer hypothesis (noting explicitly the paper's own unproved step from `IsInfoVar` to `IsObservable` `r̄̄_i = r_i`).

- **[MAJOR] `IsClassicalSector` mismatches both paper and docstring (`QuantiseEverything.lean:42-51`; `1703.04325` p. 2 col. 2)**
  - **Issue:** Paper defines a classical sector as an information medium where *the union of all its information observables is an information observable `T`*. Lean defines `IsInfoMedium Θ S_C ∧ ¬ IsSuperinfoMedium Θ M S_C`, which only constrains *disjoint* pairs of info observables and contradicts its own docstring (`L42-46`).
  - **Fix:** Define `IsClassicalSector` via `IsInfoObservable Θ M (⋃₀ {X | IsInfoObservable Θ M X})` (or existence of a greatest info observable `T`), and prove it implies `¬ IsSuperinfoMedium`.

- **[MINOR] Omitted generalized-span result (`1703.04325` p. 3 col. 2)**
  - **Issue:** Omits `r₁, r₂ ⊆ doubleBar Θ (unionAttr T)` and assumes all 4 `XZ_not_dist` pairs raw rather than deriving them from binary maximality + disjointness.
  - **Fix:** Derive `XZ_not_dist` and `r_i ⊆ doubleBar (unionAttr T)` once `M_Z, M_T` are formalized.

---

### Paper 6: `2003.07974` — *Witnessing Non-Classicality Beyond Quantum Theory* (`ConstructorTheory/Marletto/WitnessBeyondQT.lean`)

**Checks out briefly:** `MAPPING.md:197` and `WitnessBeyondQT.lean:27-28` **correctly diagnose** a genuine typo on p. 5 col. 2 of `2003.07974.pdf`, which literally prints `T₂ ∪ T_M` where `T₁ ∪ T_M` is required (since `T_M` eq. (8) and `T₁` eq. (10) both act on `Q_A ⊕ M`, whereas `T₂` eq. (11) acts on `M ⊕ Q_B`). However, Lean never formalizes `T₁`, `T₂`, or `T_M`, so the fix exists only in comments.

- **[CRITICAL] Extreme circularity + unconditionally empty `EntanglementWitnessSetup` and `NonClassical` (`WitnessBeyondQT.lean:102-250`; `2003.07974` §4 pp. 4–6, eqs. (8)–(11))**
  - **Issue:**
    1. Because of `Information.lean`'s `PossibleWithSideEffects` bug, we machine-verified both `IsEmpty (EntanglementWitnessSetup Θ MC Q_A M_sub Q_B)` and `IsEmpty (NonClassical Θ MC M_sub)` unconditionally — **every theorem/def in the file is vacuous**.
    2. Even after fixing `PossibleWithSideEffects`, **zero tasks appear in the file** (`T_M`, `T_E`, `T₁`, `T₂`, eqs. (8)–(11), `e₊₊, e₋₊`, `Task`, `Θ.Possible` are completely absent). `EntanglementWitnessSetup` bakes in `E_dist`, `not_dist_on_QA_alone`, `locality_T2_collapse` (reducing Condition 1 to a 3-line `congrArg` over unconstrained dummy symbols `H_B, qB₀`, with `Q_B` unconstrained), `same_constructor_disj`, and `same_constructor_dist`. `general_witness_theorem` just copies fields into `NonClassical`.
  - **Fix:** Formalize `T_M`, `T_E`, `T₁`, `T₂` (eqs. (8)–(11)) with `Θ.Possible (T₁.union T_M)`, derive `E_dist` from `T₂` + `{e₊₊, e₋₊}`, derive `same_constructor_dist` by composition, and derive Condition 1 from an actual local state model of `T₂`.

- **[MAJOR] `NonClassical` weakens / distorts `2003.07974` §3 p. 4 col. 1 (`WitnessBeyondQT.lean:60-85`; `2003.07974` §3 p. 4 col. 1)**
  - **Issue:**
    1. Drops maximality of `T` (`IsMaximalVar Θ {t₀, t₁}` is omitted, even though `IsMaximalVar` exists in `Information.lean:358`).
    2. Weakens Condition 1 from `∀ p ∈ e₁, p.2 ∈ v₁` to `∃ s₁, ∃ m₁ ∈ v₁, (s₁, m₁) ∈ e₁` (`L76-77`), allowing other states in `e₁` to lie in `T`!
    3. Condition 3 completely omits the second superinformation medium `S₂`, the composite `S₁ × S₂`, and incompatible observables (the docstring L82–84 falsely claims `E_dist` captures `S₂`).
    4. `MAPPING.md:200` mislabels `noncomputable def general_witness_theorem` (a `Type 1` record) as a `"Proved theorem (constructive def)"`.
  - **Fix:** Add `T_max : IsMaximalVar Θ {t₀, t₁}`, strengthen Condition 1 to `e₁.Nonempty ∧ ∀ p ∈ e₁, p.2 ∈ v₁`, and add `S₂` + `IsSuperinfoMedium Θ MC (S₁ × S₂)` + joint incompatible-observable distinguishability for Condition 3.

- **[MINOR] Three phantom names in module docstring (`WitnessBeyondQT.lean:20, 32, 34`)**
  - **Issue:** Docstring cites nonexistent `LocalityStateModel`, `witness_cond2_incompatible_with_T`, and `witness_cond3_joint_distinguishability`.
  - **Fix:** Remove or align docstring references.

---

### Paper 7: `2009.04588` — *The Information-Theoretic Foundation of Thermodynamic Work Extraction* (`ConstructorTheory/Marletto/WorkExtraction.lean`)

**Checks out briefly:** `work_two_step_cycle` (`L83-131`) genuinely derives the omitted `n = 1` catalytic cycle on `(Q × Q) × Q` from `W.eq2_possible` + serial/parallel composition + `ApplyToRegs13`, and `work_output_pairs_disjoint` (`L135-137`) is sound.

- **[CRITICAL] `work_n_copy_generation` and Theorem 1 beg the question via `hLiftStep` and orphan `work_two_step_cycle` & `W.eq2_possible` (`WorkExtraction.lean:161-235`; `2009.04588` §2 p. 4, eq. (4), Thm 1)**
  - **Issue:** `work_two_step_cycle` is **never called anywhere**. `work_n_copy_generation` takes `hLiftStep : ∀ n, Possible {(iterOut w₊ p n ×ˢ (w₀×w₀), iterOut w₊ p n ×ˢ p), ...}` as a raw hypothesis — for `n = 0`, `hLiftStep 0` *already assumes* the reassociated `work_two_step_cycle`, and for every `n` it directly assumes the exact inductive step! Consequently, **neither `work_n_copy_generation` nor `work_variable_distinguishable` (Theorem 1) ever uses `W.eq2_possible`**, contradicting the docstring (`L21-23`).
  - **Fix:** Replace `hLiftStep` with a general register-wiring/locality principle (`LiftToFirstAndLast` + associativity reindexing `(Q × Q) × Q ≃ Q × (Q × Q)`) and actually derive the `n`-th step from `work_two_step_cycle`.

- **[CRITICAL] `AsymptoticDistPrinciple` is logically INCONSISTENT (`WorkExtraction.lean:212-218`; `2009.04588` p. 3 & App. A p. 6)**
  - **Issue:** Omits `.Nonempty` on `w₀, p₁, p₂`. We machine-verified in Lean 4 (`asymp_inconsistent`) that `AsymptoticDistPrinciple Θ → DistDisjoint Θ → StabilizationPossible Θ → False` (setting `a₁ = a₂ = {true}` and `w₀ = p₁ = p₂ = ∅` forces `Dist Θ {true} {true}`)!
  - **Fix:** Require `w₀.Nonempty`, `p₁.Nonempty`, `p₂.Nonempty` (and add `.Nonempty` fields to `WorkMedium2009`, whose docstring L52 falsely claims its attributes are nonempty).

- **[CRITICAL] `DeterministicWorkExtraction` & Corollary are circular and never invoke Theorem 1 (`WorkExtraction.lean:241-272`; `2009.04588` p. 3 eq. (3), p. 4 Corollary)**
  - **Issue:** `DeterministicWorkExtraction` never requires `{w x, w x'}` to be a `WorkMedium2009` and never calls `work_variable_distinguishable`. Instead, it bakes in both `work_dist : Dist Θ (w x) (w x')` and `pullback_dist : Possible {...} → Dist Θ (w x) (w x') → Dist Θ x x'`, reducing the Corollary to 5 lines.
  - **Fix:** Require `w₀.Nonempty`, `IsVariable (f '' X)`, and a `WorkMedium2009` witness for each `{w x, w x'}` (`x ≠ x'`), invoke `work_variable_distinguishable`, and derive distinguishability pullback via composition.

- **[CRITICAL] `appendix_C_orthogonality` drops the entire Hilbert-space proof (`WorkExtraction.lean:283-292`; `2009.04588` App. C pp. 7–8, eqs. (8)–(10))**
  - **Issue:** Despite docstring L29–33 and `MAPPING.md:204` citing eqs. (8)–(10), there is **no unitary `U`**, **no projectors `Π₁, Π₂, T₁, T₂`**, **no `n`-fold tensor product**, **no cross-norm `‖T̂₁^(n) T̂₂^(n)‖ = ‖T₁ T₂‖^n`**, and **no Cauchy–Schwarz**. The theorem literally proves only: `0 ≤ c < 1 → (∀ n, ‖⟪P₁, P₂⟫_ℂ‖ ≤ c^n) → ⟪P₁, P₂⟫_ℂ = 0`.
  - **Fix:** Formalize the unitary iteration, projector containment, cross-norm bound, and Cauchy–Schwarz inequality on inner-product spaces (or honestly downgrade the docstring and `MAPPING.md` to "scalar contraction squeeze").

- **[MAJOR] Phantom docstring declaration & omitted Condition (i) (`WorkExtraction.lean:28, 54-63`)**
  - **Issue:** Docstring L28 cites `Appendix B (energy_class_equiv)`, which does not exist in the file; `WorkMedium2009` omits Condition (i) (`{w₊ → w₀}ˣ ∧ {w₀ → w₊}ˣ`) and `.Nonempty` on `wPlus, wZero, wMinus`. (Note: the docstring's observation that Condition (i) is not needed in Theorem 1's proof is mathematically true.)
  - **Fix:** Remove the phantom docstring reference and add `.Nonempty` fields to `WorkMedium2009`.

---

### Paper 8: `2009.14649` — *Emergence of Constructor-Based Irreversibility in Quantum Systems* (`ConstructorTheory/Marletto/Irreversibility.lean`)

**Checks out briefly:** `homogenizer_single_use_closed_form` (`L82-87`) and `homogenizer_single_use_converges` (`L92-104`) are algebraically clean and correct for the scalar Bloch recurrence.

- **[CRITICAL/MAJOR] Audit theorem `homogenizer_fixed_N_iterated_limit_diverges` is disconnected, conflates approximations, and `MAPPING.md:203` misstates eq. (13)** — see **Section 2.1** below for the complete mathematical and formalization analysis.
- **[MAJOR] Unused definitions & missing eq. (10)–(11) fidelity error (`Irreversibility.lean:9, 55, 61, 68, 92-104`; `2009.14649` eqs. (1)–(11))**
  - **Issue:** `ConstructorBasedIrreversible` (`L55`), `ApproxConstructorMetrics` (`L61`), `ApproxConstructorMetrics.relDet` (`L68`), and `import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds` (`L9`) are **completely unused**. `homogenizer_single_use_converges` proves Bloch-coordinate convergence `β_N → α₀` rather than fidelity-error convergence `ε_N = 1 - F(ρ_{Q,N}, ρ_y) → 0` (eqs. (10)–(11)), and never connects `p` to `(Real.cos η)^2` (despite docstring L31 writing `c^(2N)`). "Claim 1" (`L92`) is a fabricated label.
  - **Fix:** Instantiate `ApproxConstructorMetrics` for the homogenizer, define fidelity errors `ε_N` (eq. (10)) with `p = (Real.cos η)^2` (`η ∈ (0, π/2)`), prove `ε_N → 0`, and prove the divergence/3-regime theorems directly on `ApproxConstructorMetrics.relDet`.

---

### Paper 9: `2205.11310` — *The Irreversibility Cost of Purifying Szilard's Engine* (`ConstructorTheory/Marletto/SzilardErasure.lean`)

**Checks out briefly:** This is **by far the strongest module in PR #12**. `sigmaN_antitone`, `sigmaN_convex`, `sigmaPerf_convex`, `cnotMat_unitary`, `cnot_unitary_constructor_irreversibility` (`4×4` unitary CNOT witness), `blochMP_eq_one_sub_blochPM`, `bloch_duality_sum_one` (eq. (33)), `bloch_duality_swap` (eq. (29)), `blochPM_single_use`, `one_sub_lt_sqrt_one_sub_sq`, and `erasure_single_use_asymmetry` (Table 1, eqs. (39)–(47) for `n = 1`) are all genuine, non-trivial, mathematically rigorous proofs! Furthermore, the Lean recurrence cleanly fixes ~8 index/tilde typos in Appendices A–C of `2205.11310`.

- **[MAJOR] Logical gap in `erasure_diagonal_duality` (`SzilardErasure.lean:47-49, 308-312`; `2205.11310` §2.1 eq. (11) & p. 6)** — see **Section 2.2** below for the full analysis (`α_N^N + β_N^N = 1` alone does not prove `R_N^N ↛ 0`; one needs monotonicity `β_N^N ≥ α_N^N` for `p ∈ [1/2, 1)` + defining general `n`-use `errPM, robPM, relDetPM`).
- **[MAJOR] `ExactConstructorModel` omits density-operator domain (`SzilardErasure.lean:64-124`; `2205.11310` §1.2 eqs. (2)–(5))**
  - **Issue:** `sigmaN` ranges over the entire real vector space `M_C` rather than the convex set of density operators (Hermitian, PSD, trace-1). Thus `sigmaN` is an affine subspace and `ha : 0 ≤ a, hb : 0 ≤ b` are unused (`_ _`) in the base case of `sigmaN_convex` (`L104`).
  - **Fix:** Add `states : Set M_C`, `states_convex : IsConvexSet states`, and `outC_preserves : ∀ ρ ∈ states, outC ρ ∈ states` to `ExactConstructorModel` and restrict `sigmaN` to `M.states`.
- **[MAJOR] `cnot_unitary_constructor_irreversibility` disconnected from `ExactConstructorModel`/`sigmaPerf` and misattributed to §1.2.2 as "Theorem 2" (`SzilardErasure.lean:32-36, 179-209`; `MAPPING.md:214`)**
  - **Issue:** The `4×4` CNOT proof is completely sound, but (a) it never instantiates `ExactConstructorModel` to prove `maxMixed ∈ sigmaPerf cnotFwd` and `sigmaN cnotRev 0 = ∅`; (b) `2205.11310` has no numbered "Lemma 1", "Theorem 2", or "Proposition 5", and §1.2.2 does not use CNOT (CNOT is a formalization-supplied concrete witness for §1.2.2's existence claim).
  - **Fix:** Instantiate `ExactConstructorModel` for `cnotMat` / `cnotMatᴴ` on trace-1 `2×2` matrices, remove fabricated theorem numbers, and credit CNOT as a concrete witness realizing §1.2.2.
- **[MINOR] Unnecessary `n = 1` restriction & ghost docstring name (`SzilardErasure.lean:30, 350-443`)**
  - **Issue:** `erasure_single_use_asymmetry` only covers `n = 1`, even though proving `α_j^n, β_j^n ∈ (0, 1)` for all `j, n ≥ 1` immediately extends the exact same proof to **all** `N ≥ 1, n ≥ 1` (all of Table 1 and eqs. (39)–(47)). Also docstring L30 cites nonexistent `sigmaOne_convex`.
  - **Fix:** Generalize `errPM1/robPM1` to general `(p, N, n)`, prove `erasure_finite_asymmetry` for all `N ≥ 1, n ≥ 1`, and remove `sigmaOne_convex` from the docstring.

---

### Paper 10: `2411.01285` — *On the Role of Locality in the BMV Effect* (`ConstructorTheory/Marletto/LocalityBMV.lean`)

**Checks out briefly:** `ctLocality_implies_noSignalling` (`L82-85`) and `noSignalling_not_implies_ctLocality` (`L106-119`) are valid toy-model statements within `BipartiteTheory` (though disconnected from `ConstructorTheory.Theory`).

- **[CRITICAL] `IsFaithfulObs` misreads Raymond-Robichaud's "1:1 dynamics" theorem and is FALSE in quantum theory (`LocalityBMV.lean:71-74, 94-100`; `2411.01285` §3 p. 3 col. 2)**
  - **Issue:** `2411.01285` §3 p. 3 cites Raymond-Robichaud for theories with **1:1 (bijective / reversible) dynamics**. Lean defines `IsFaithfulObs := Function.Injective T.obsB` ("observable properties of `B` uniquely determine its ontic state"), which is **physically false in quantum theory**: distinct Bell states `|Φ⁺⟩, |Φ⁻⟩` have distinct Heisenberg descriptors on `B` (carrying locally inaccessible phase) yet identical reduced density matrix `ρ_B = I/2`! This reduces `ctLocality_iff_noSignalling_of_faithful` to the 1-line `f x = f y ↔ x = y`.
  - **Fix:** Remove the misattribution to Raymond-Robichaud's 1:1 dynamics theorem; either formalize reversible-dynamics operational equivalence or prove in finite-dimensional QM the Heisenberg/Schrödinger equivalence between `Tr_A((U_A ⊗ I_B) ρ (U_Aᴴ ⊗ I_B)) = Tr_A(ρ)` and `(U_Aᴴ ⊗ I_B)(I_A ⊗ Q_B)(U_A ⊗ I_B) = I_A ⊗ Q_B`.

- **[CRITICAL] `SatisfiesFactorMicrocausality` is NOT eq. (6) microcausality (`LocalityBMV.lean:76-80, 88-92`; `2411.01285` §3 pp. 3–4, eq. (6))**
  - **Issue:** Eq. (6) of `2411.01285` is the operator commutator `[Q̂_A, Q̂_B] = 0` for space-like separated observables. Lean's `SatisfiesFactorMicrocausality` has no operators, commutators, or `OpB` — it merely stipulates `opA u (a, b) = (f a, b)`, making `microcausality_implies_ctLocality` a 3-line `rw` triviality.
  - **Fix:** Formalize eq. (6) on an operator/matrix algebra (`Q_A * Q_B = Q_B * Q_A`) and prove that any unitary `U_A` commuting with `Q_B` preserves `B`'s Heisenberg observables (`U_Aᴴ * Q_B * U_A = Q_B`).

- **[CRITICAL] `nonlocal_classical_mediator_countermodel` shows neither entanglement nor a valid mediator (`LocalityBMV.lean:122-136`; `2411.01285` §2 eqs. (1)–(4), §4 pp. 5–6)**
  - **Issue:** Exhibits `fun ⟨a, m, b⟩ => (a, m, xor a b)` on `Bool × Unit × Bool`. A classical Boolean CNOT creates **classical correlation**, not **quantum entanglement** (classical correlation is trivially achievable locally!), `M = Unit` is not even an information medium (fails `Nontrivial`), and the theorem is a 1-line `rfl` disconnected from `WitnessBeyondQT` and §2 eqs. (1)–(4).
  - **Fix:** Formalize §2 eqs. (1)–(4) in `Matrix` form: prove states diagonal in `σ_z` on `M` are separable, whereas a direct non-local `A`–`B` entangling unitary (`CNOT_{AB} (H_A ⊗ I_B) ⊗ I_M`) creates genuine entanglement across a 1-bit classical mediator `M`.

- **[MINOR] Stale docstring names & unused imports (`LocalityBMV.lean:8, 22, 31, 41-45`)**
  - **Issue:** Docstring cites nonexistent `SatisfiesMicrocausality` and `nonlocal_classical_entanglement`; imports `WitnessBeyondQT` and opens `Task, Theory, Information, WitnessBeyondQT` without using any of them.
  - **Fix:** Align docstring names and remove unused imports/opens (or connect to `WitnessBeyondQT`).

---

### Paper 11: `2505.08692` — *Constructor Theory of Time* (`ConstructorTheory/Marletto/Time.lean`)

**Checks out briefly:** `uniform_implies_pointwise` (`L60-63`), `pointwise_not_implies_uniform` (`L68-95`), and `null_task_possible_of_disjoint` (`L120-134`) are genuine, non-trivial proofs (and the docstrings honestly note the per-substrate `Task.empty S` mismatch with D&M §5's substrate-less null task). Note minor wording mismatch: `UniformlyPossible` quantifies over a family of *tasks* on a fixed substrate `S` rather than a family of *substrates* `𝓟` (matching eq. (6), slightly narrower than eqs. (4)–(5)).

- **[CRITICAL] `sameDuration_equivalence`, `shorterDuration_irrefl`, and `shorterDuration_asymm` are 100% circular (`Time.lean:182-218`; `2505.08692` §6 pp. 9–10, eqs. (8)–(9))**
  - **Issue:** `TimerFamily` literally assumes `eq_iff_sameDuration : SameDuration (timer i) (timer j) ↔ dur i = dur j`, so `sameDuration_equivalence` just pulls back equality on `ℝ` (`rfl`, `.symm`, `.trans`) and `shorterDuration_irrefl` is 1 line. `shorterDuration_asymm` takes an extra hypothesis `hStrict : ShorterDuration i j → dur i < dur j` and returns `lt_asymm`, leaving `F.lt_implies_shorter` (`L189`) completely unused!
  - **Fix:** Derive reflexivity/symmetry/transitivity of `SameDuration` and irreflexivity/asymmetry of `ShorterDuration` from genuine structural axioms on `IsolatedTheory` + `one_static` + `disj_running_one`, and then construct duration labels via `Quotient`.

- **[CRITICAL] `identical_timers_synchrony` is circular AND `IdenticalIsolationSynchrony` is physically FALSE (`Time.lean:224-235`; `2505.08692` §6 p. 10)**
  - **Issue:** `identical_timers_synchrony` is the 1-line contrapositive of `IdenticalIsolationSynchrony` (and never uses `C : Timer Θ I` except for `C.S`). Worse, `IdenticalIsolationSynchrony` asserts `I.IsolatedPossible (singleTask (x ×ˢ x) (y₁ ×ˢ y₂)) → y₁ = y₂`, which is **false for overlapping attributes**: if isolated `C` evolves from `x` to state `s`, and `y₁ = {s}`, `y₂ = {s, s'}`, then `(s, s) ∈ y₁ ×ˢ y₂` even though `y₁ ≠ y₂`!
  - **Fix:** Weaken to `Disjoint y₁ y₂ → ¬ I.IsolatedPossible (singleTask (x ×ˢ x) (y₁ ×ˢ y₂))` (or derive from a deterministic isolated evolution function `evol : S → S`).

- **[CRITICAL] `dynamics_rate_unique` is disconnected from `TimerDynamics` and not in the paper (`Time.lean:242-278`; `2505.08692` §7 pp. 10–11, eqs. (10)–(11))**
  - **Issue:** `D.step_possible` (eq. (10)), `D.attr`, `F.timer`, `F.dur_pos`, `F.eq_iff_sameDuration`, `F.lt_implies_shorter`, `Θ`, `I`, and `P` are **all unused**! `D.attr` and `D.val` are completely uncoupled. The theorem is pure textbook `ε/2` uniqueness of limits in `ℝ`, which is not a theorem of `2505.08692`.
  - **Fix:** Couple `attr` and `val` (disjoint non-static attributes indexed by `v`) and prove a genuine constructor-theoretic property of eq. (10) (e.g., additive duration composition `(attr λ, 0, 0) → (attr (λ + Δλ₁ + Δλ₂), 1, 1)`), or remove `dynamics_rate_unique`.

- **[MAJOR] `NullConstructor` & `Timer` contradict §5–6 (`Time.lean:141-165`; `2505.08692` §§5–6 pp. 8–9)**
  - **Issue:** `NullConstructor` omits `¬ StaticAttr I zero`, `¬ StaticAttr I running`, `0 → R`, and `R → 1` (leaving `StaticAttr` dead code). `Timer extends NullConstructor` inherits `running_dist_one : Dist Θ running one`, which directly contradicts `2505.08692` §6 p. 9 (*"The halt flag cannot always be chosen to coincide with the attribute `1`, as the latter may not belong to a set of distinguishable states"*). `IsolatedTheory` also omits composite-isolation closure (§4 p. 6).
  - **Fix:** Remove `running_dist_one` from `NullConstructor` (keep distinguishability only on the halt flag in `Timer`), add non-staticity of `0, R` and `0 → R → 1`, and add composite-isolation closure to `IsolatedTheory`.

---

### Paper 12: `2606.07352` — *Tests of Constructor Theory* (`ConstructorTheory/Marletto/TestsOfCT.lean`)

**Checks out briefly:** `V_T_submodule` (`L53-68`) faithfully captures App. A.2 eq. (4) (cleanly fixing the paper's swapped tensor order `|x⟩ ⊗ |ψ⟩` vs `H_C ⊗ H_S`). `CaratheodoryUltimatePrinciple` (`L134-136`) and its four topological propositions (`L140-188`) are mathematically sound and non-circular.

- **[CRITICAL] `V_CT_submodule` misrepresents Appendix A.2 eq. (6) (`TestsOfCT.lean:90-126`; `2606.07352` App. A.2 pp. 30–31, eqs. (5)–(6))**
  - **Issue:** Eq. (6) of `2606.07352` fixes an invariant subspace `W_T ⊆ V_T` and defines `V_{C_T}` as the **1-step preimage into `W_T`**: `{ψ ∈ H_C | ∀ x ∈ Σ(X^(S)), U(x ⊗ ψ) ∈ W_T^(C) ⊗ Σ(Y^(S))}` ("states that either belong to `W_T` or are mapped into it after a single application of `U`"). Lean instead defines `V_CT_submodule` as `sSup {W | IsConstructorInvariant ... W}` — the **largest** invariant subspace! These are **not equal**: take `U = I` on `H_C = ℂ²` with minimal invariant `W_T = ℂ|0⟩`; paper eq. (6) gives `ℂ|0⟩`, while Lean's `V_CT_submodule` gives `ℂ²`! (Note also a genuine flaw in the paper itself: a unique "smallest non-trivial" invariant subspace `W_T` does not exist in general.)
  - **Fix:** Define `V_CT_preimage W_T := V_T_submodule t U SX (OutSub W_T)` directly for eq. (6), prove `W_T ≤ V_CT_preimage W_T ≤ V_CT_max` and that `V_CT_preimage W_T` is constructor-invariant when `OutSub` is monotone, and document the distinction from `sSup` (plus the paper's "smallest" ambiguity).

- **[MAJOR] `IsConstructorInvariant` drops `W ≠ ⊥` and provenance note (`TestsOfCT.lean:74-86`; `2606.07352` App. A.2 eq. (5) p. 30)**
  - **Issue:** Omits `W ≠ ⊥` ("non-trivial subspace `W_T ⊆ V_T`"), so `⊥` trivially satisfies `IsConstructorInvariant` even when no constructor exists (`V_T = ⊥`). Also note App. A.2 is copied nearly verbatim from `2009.04588` App. A p. 6 rather than being original to `2606.07352`.
  - **Fix:** Explicitly distinguish non-trivial invariant subspaces (`W ≠ ⊥`) and note the App. A.2 provenance.

- **[MINOR] §4.3 theorems attributed to p. 27 do not appear in the paper (`TestsOfCT.lean:140-188`; `MAPPING.md:276-277`)**
  - **Issue:** `2606.07352` §4.3 p. 27 states only the 1-sentence conjecture and calls formalizing it "work in progress". None of the 4 Lean theorems appear in the paper; also note that under a discrete topology on `Task S`, `CaratheodoryUltimatePrinciple` forces every task to be impossible.
  - **Fix:** Clarify in `MAPPING.md:276-277` that these are Lean-side topological characterizations / sanity checks, not theorems proved in §4.3.

---

## 2. Deep Audit of the Two Flagged Limit Claims (Focus 2)

### 2.1 Flagged Claim 1: `2009.14649` Eqs. (7), (12), (13) & `homogenizer_fixed_N_iterated_limit_diverges`

- **What `2009.14649.pdf` actually states:**
  - Eq. (6) (p. 2): $\delta_{\mathcal{E}[T]}(n) \doteq \epsilon / S_{\mathcal{E}[T]}(n)$, where $\epsilon$ is the **single-use** error ($\epsilon_N$ in eq. (10), independent of $n$).
  - Eq. (7) (p. 2): $\lim_{\epsilon \to 0} \lim_{n \to \infty} \delta_{\mathcal{E}[T]}(n) = 0$, explicitly insisting: *"Note that the order of the limits is relevant for the correct physical interpretation: for a fixed accuracy $\epsilon$, we let the number of usages go to infinity."*
  - Eqs. (12)–(13) (p. 3): *"For small $\eta$, it is possible to show two facts:"*
    $$\lim_{N\to\infty}\lim_{n\to\infty} \delta_{H_N[T]}(n) = 0 \quad (12), \qquad \lim_{N\to\infty}\lim_{n\to\infty} \delta_{H_N[T^\sim]}(n) \to \infty \quad (13).$$
  - Page 5 & Fig. 4: Plots along the diagonal $N = n \in \{1,\dots,10\}$ ($\eta = 0.3, 0.12$) for three curves: (i) exact entangled rest, (ii) separable rest, and (iii) the further power-law approximation $S_{\mathcal{E}[T]}(n) \approx S_{\mathcal{E}[T]}(1)^n$, claiming the latter *"allows finding an analytical solution for $\delta_{H_N[T]}(n)$ and $\delta_{H_N[T^\sim]}(n)$, satisfying the conditions in Eqs. (12) and (13), respectively."*

- **Is the formalization's criticism of `2009.14649` mathematically correct?**
  - **YES for eq. (12), NO for eq. (13), with a crucial exact-dynamics nuance missed by the formalization:**
    1. **Under the paper's power-law approximation $S_N(n) = S_N(1)^n$:** For every finite $N \ge 1$ and $p = \cos^2\eta \in (0, 1)$, $\epsilon_N > 0$ and $0 < S_N(1) < 1$, so $\lim_{n\to\infty} \epsilon_N / S_N(1)^n = +\infty$ for **both** $T$ and $T^\sim$. Thus the paper's p. 5 claim that $S_N(n) \approx S_N(1)^n$ yields an analytical solution satisfying eq. (12) is **flatly false** as an iterated limit (the authors evidently took $N = n$ instead of fixed-$N$, $n\to\infty$).
    2. **Under the EXACT entangled dynamics (and the true separable-rest dynamics, WITHOUT $S(n) = S(1)^n$):** At fixed $N$, as $n \to \infty$ the $N$-qubit reservoir polarizes completely to the input state ($|0\rangle\langle 0|^{\otimes N}$ for $T$, $(I/2)^{\otimes N}$ for $T^\sim$), so $S_{H_N}(n) \to F((I/2)^{\otimes N}, |0\rangle\langle 0|^{\otimes N}) = 2^{-N}$ (NOT $0$!). With single-use $\epsilon_N = \frac{1 - \sqrt{1 - p^{2N}}}{2} \in [\frac{1}{4} p^{2N}, \frac{1}{2} p^{2N}]$ and $\tilde\epsilon_N = \frac{1}{2} p^N$, the true iterated limit has **three exact regimes**:
       - **Small $\eta$** ($2p^2 > 1 \iff 0 < \eta < \arccos(2^{-1/4}) \approx 0.5719\text{ rad}$ — **the paper's stated "small $\eta$" regime**, including Fig. 4's $\eta = 0.3, 0.12$): **BOTH** $\lim_{N\to\infty}\lim_{n\to\infty} \delta_{H_N[T]}(n) = +\infty$ and $\lim_{N\to\infty}\lim_{n\to\infty} \delta_{H_N[T^\sim]}(n) = +\infty$. Thus **eq. (12) is false in the paper's small-$\eta$ regime even without $S(n) = S(1)^n$**!
       - **Intermediate $\eta$** ($\arccos(2^{-1/4}) < \eta < \pi/4 \approx 0.7854\text{ rad}$, i.e., $2p^2 < 1 < 2p$): **eq. (12) $= 0$ AND eq. (13) $= +\infty$ both literally hold** (as a mathematical artifact of eq. (6) using single-use $\epsilon_N$ while the reservoir decays to $2^{-N}$)!
       - **Strong $\eta$** ($\pi/4 < \eta < \pi/2$, i.e., $2p < 1$): **both** converge to $0$.

- **Does `homogenizer_fixed_N_iterated_limit_diverges` actually capture eqs. (7), (12), (13), and does `MAPPING.md` overclaim?**
  - **[MAJOR] Does NOT capture the equations:** `Irreversibility.lean:114-137` is a completely generic 1-variable calculus lemma (`0 < ε → 0 < s < 1 → ε / s^n → +∞`) that never mentions `homogenizerSingleUse`, `ApproxConstructorMetrics`, `relDet`, $\epsilon_N$, or $S_N(1)$.
  - **[MAJOR] `MAPPING.md` overclaims / errs in two ways:**
    1. `MAPPING.md:203` says *"eqs. (12)–(13) as literally written are mathematically false for fixed `N` as `n → ∞`."* **Eq. (13) is NOT false** ($\lim_{N\to\infty}\lim_{n\to\infty} \delta_{H_N[T^\sim]}(n) = +\infty$ holds under both $S(n)=S(1)^n$ and the exact small-$\eta$ model); only **eq. (12)** fails!
    2. `Irreversibility.lean:35, 110` and `MAPPING.md:201` conflate the *separable-rest approximation* (where $S_N(n) \to 2^{-N}$) with the further *power-law approximation* $S_N(n) = S_N(1)^n$ (where $S_N(n) \to 0$).
  - **Fix:** Instantiate `ApproxConstructorMetrics` for the homogenizer under $S_N(n) = S_N(1)^n$ (proving $\epsilon_N > 0$ and $0 < S_N(1) < 1$), apply the divergence lemma to `M.relDet N n`, **and** prove the exact 3-regime classification for $S_N(\infty) = 2^{-N}$. Correct `MAPPING.md:201-203`.

### 2.2 Flagged Claim 2: `2205.11310` Eq. (11) & `erasure_diagonal_duality`

- **What `2205.11310.pdf` actually states:**
  - Eqs. (8)–(10) (p. 6): Now uses the **$n$-th-use** error $\epsilon_N^n = 1 - F(\rho_N^n, \xi_j^0)$ and robustness $\delta_N^n = F(\xi_{N_{\mathrm{tot}}}^n, \xi_j^{0\otimes N})$, with $R_N^n = \epsilon_N^n / \delta_N^n$.
  - Eq. (11) (p. 6): Criterion $\lim_{n,N\to\infty} R_N^n = 0 \implies$ task is possible; $= \infty \implies$ task need not be possible.
  - **Page 6 right col (the actual claim):** *"For a weak coupling of $\eta = 0.01$, the surfaces of relative deterioration for the two directions of the task are shown in figures 6(a) and (c). For large $N$ and $n$, $R_N^n \to 0$ for the pure-to-mixed case and $R_N^n \to \infty$ for the mixed-to-pure case. Using equation 11, the pure-to-mixed task is possible..."*

- **Is the formalization's criticism of `2205.11310` mathematically correct?**
  - **YES — 100% mathematically correct, and provably so with an elementary lower bound!**
    - By induction on the coupled recurrence, $\alpha_j^n \ge \alpha_j^{n-1}$ and $\beta_j^n \ge \beta_j^{n-1}$, hence $\beta_{j-1}^n \ge \alpha_j^{n-1}$ for all $j, n \ge 1$ and $p \in [0, 1)$.
    - Subtracting the recurrences gives $\beta_j^n - \alpha_j^n = (2p - 1)(\beta_{j-1}^n - \alpha_j^{n-1}) \ge 0$ for every weak/moderate coupling $p = \cos^2\eta \in [1/2, 1)$ (i.e. $0 < \eta \le \pi/4$, including $\eta = 0.01, 0.1$).
    - Combining $\beta_N^N \ge \alpha_N^N$ with exact duality $\alpha_N^N + \beta_N^N = 1$ gives **$\beta_N^N \ge 1/2$ for all $N \ge 1$**, forcing:
      $$R_N^N = \frac{\epsilon_N^N}{\delta_N^N} \ge \epsilon_N^N = \frac{1 - \sqrt{1 - (\beta_N^N)^2}}{2} \ge \frac{2 - \sqrt{3}}{4} \approx 0.06699 > 0 \qquad \forall N \ge 1.$$
    - Numerically, even at $\eta = 0.01$, $R_N^N$ drops only to a minimum $\approx 0.406$ around $N = n \approx 300$ and then **explodes**: $R_{500}^{500} = 0.464$, $R_{1000}^{1000} = 2.346$, $R_{1500}^{1500} = 156.3$. Fig. 6(a) only appeared to decrease because it truncated at $N = n = 60$ ($N\eta^2 = 0.006 \ll 1$, where $R_{60}^{60} = 0.446$), and Fig. 7 ($\eta = 0.1$, $R_{20}^{20} = 0.270$, $R_{60}^{60} = 1.285$) misattributed the same $N\eta^2 \sim O(1)$ turnaround to "strong coupling / neglected entanglement". Furthermore, the unrestricted joint limit $\lim_{n,N\to\infty} R_N^n$ fails to exist at any fixed $\eta \in (0, \pi/2)$ (iterated $N\to\infty$ first gives $0$ for both; $n\to\infty$ first gives $+\infty$ for both).

- **Does `erasure_diagonal_duality` actually capture / prove this refutation, and does `MAPPING.md` overclaim?**
  - **[MAJOR] Logical gap in Lean (`SzilardErasure.lean:308-312`) & overclaim in `MAPPING.md:220`:**
    1. `erasure_diagonal_duality` proves **only** `alphaPM p N N + betaPM p N N = 1 ∧ betaMP p N N = alphaPM p N N`. That identity **alone does NOT imply $R_N^N \not\to 0$** (without proving $\beta_N^N \ge 1/2$, $\beta_N^N$ could hypothetically decay to $0$ while $\alpha_N^N \to 1$). Moreover, `SzilardErasure.lean` does not even define general $n$-use `errPM p N n`, `robPM p N n`, or `relDetPM p N n` (only `n = 1`)!
    2. `MAPPING.md:220` also slightly misidentifies the target: eq. (11) itself is a *criterion*; the false claim is **p. 6 right col** asserting that the pure-to-mixed homogenizer satisfies $R_N^n \to 0$ at fixed $\eta = 0.01$.
  - **Fix:** Define general `(p, N, n)` versions of `errPM`, `robPM`, `relDetPM`, prove monotonicity `blochPM_mono_n`, deduce `1/2 ≤ betaPM p N N` for `1/2 ≤ p < 1`, prove `(2 - Real.sqrt 3) / 4 ≤ relDetPM p N N`, and conclude `¬ Filter.Tendsto (fun N => relDetPM p N N) Filter.atTop (nhds 0)`.

---

## 3. Adequacy & Faithfulness of Infinite-Ensemble and Approximate-Constructor Assumptions (Focus 3)

| Paper / Module | Paper's Mechanism | Lean Encoding | Verdict & Key Defects |
|---|---|---|---|
| `1405.5563` Principle IX (`Information.lean:269-286`) | Infinite ensemble `S^(∞)` with topology/accuracy measure (§2 p. 8, §6 pp. 18–19); Principle IX states any two disjoint intrinsic attributes are ensemble distinguishable (`x^(∞) ⊥ y^(∞)`), then §8.3 and §8.6 apply it by iterating cloning / repeated measurement. | Split into two task-specific axioms: `PrincipleIX_CloneImpliesDist` (L269) and `PrincipleIX_RepeatedMeasImpliesDist` (L277). | **Inadequate / circular (MAJOR–CRITICAL):** Rather than axiomatizing a single reusable ensemble-distinguishability principle on `n`-copy generators (or an abstract `S^(∞)`), Lean bakes the exact conclusions of **Theorem 8.3** and **Theorem 8.6** into two bespoke axioms, reducing Theorem 8.6 to 1 line and skipping the iterated-preparation step of Theorem 8.3. Worse, `PrincipleIX_RepeatedMeasImpliesDist` assumes `Disjoint k (ψ x)` instead of deriving it. |
| `1507.03287` E1–E2 (`Probability.lean:142-150`) | Infinite ensembles `S^(∞)` + unspecified topology used to define `X`-partitions of unity (conditions E1–E2, §5 pp. 26–30) and prove permutation equivariance (§6 pp. 30–31). | Axiomatized as `XPartitionOfUnity` (a simplex-valued `weight : Attribute S → ι → ℝ` with `nonneg`, `sum_one`, and `perm_equivariant`). | **Abstraction choice reasonable in principle, execution broken (CRITICAL):** Abstracting away the paper's genuinely underspecified `S^(∞)` topology into an axiomatized simplex map is defensible *if documented honestly and axiomatized faithfully*. However, `perm_equivariant` (`L148-149`) is completely broken (it concludes `∑ i, weight z' i = 1`, which is redundant with `sum_one z'`, instead of `weight (Π z) i = weight z (π i)`), and `XPartitionOfUnity` is never connected to `Theory`, `X`-measurers, Table 1 (`T1, T2, R1–R4`), or `GameValuation`. |
| `2009.04588` Asymptotic Distinguishability (`WorkExtraction.lean:212-218`) | App. A p. 6: for any two disjoint attributes `x, x'`, the infinite-copy attributes `x^(∞), x'^(∞)` on `S^(∞)` are distinguishable. | `AsymptoticDistPrinciple`: `Disjoint p₁ p₂ → (∀ n, Possible {(iterIn a₁ w₀ n, iterOut a₁ p₁ n), (iterIn a₂ w₀ n, iterOut a₂ p₂ n)}) → Dist Θ a₁ a₂`. | **Unsound / inconsistent (CRITICAL):** Missing `.Nonempty` on `w₀, p₁, p₂` makes `AsymptoticDistPrinciple` **provably inconsistent** with `DistDisjoint ∧ StabilizationPossible` (`asymp_inconsistent` verified in Lean 4). Also over-specialized to eq. (4)'s catalytic `Q × (Q × Q)^n` signature instead of general `n`-copy distinguishability of any disjoint nonempty `p₁, p₂`. |
| `2009.14649` & `2205.11310` Approximate Constructors (`Irreversibility.lean:61-70`, `SzilardErasure.lean:64-124`) | Exact accuracy $\epsilon$, $n$-use steadiness $S(n)$ / robustness $\delta_N^n$, and relative deterioration $\delta(n)$ / $R_N^n$ on finite-$N$ quantum homogenizers; exact nested sets $\Sigma_T^{(n)}$ and $\Sigma_{C_T}$. | `ApproxConstructorMetrics` (unused!), `ExactConstructorModel` (missing density-matrix domain), Bloch recurrences (only `n = 1` error/robustness defined). | **Partially adequate (MAJOR):** `SzilardErasure.lean`'s exact Bloch recurrences and `n = 1` fidelity formulas are the most faithful approximate-constructor code in the repo, but `ApproxConstructorMetrics` is dead code, `ExactConstructorModel` lacks the convex state domain, and general `n`-use `errPM/robPM/relDetPM` are missing. |

---

## 4. Lean-Level Issues & Core Library Consistency (Focus 4)

### 4.1 Inconsistencies & Name Collisions with the Existing Core Library
- **[MAJOR] Name collisions with `ConstructorTheory/CTRestatement.lean`:**
  - `Information.lean:63` defines `ConstructorTheory.Marletto.Information.IsVariable`, duplicating `ConstructorTheory.IsVariable` (`CTRestatement.lean:48`).
  - `Information.lean:114` defines `ConstructorTheory.Marletto.Information.cloneTask`, duplicating `ConstructorTheory.cloneTask` (`CTRestatement.lean:52`).
  - `Information.lean:54` defines `singleTask`, duplicating `ConstructorTheory.single` (`CTRestatement.lean:92`).
  - `ConstructorTheory.lean` imports **both** `CTRestatement` and all 12 `Marletto` modules; any downstream file opening both `ConstructorTheory` and `ConstructorTheory.Marletto.Information` hits immediate ambiguity on `IsVariable` and `cloneTask`.
  - Furthermore, `CTRestatement.lean` defines simplified `IsInfoVariable` and `IsSuperinformationMedium`, and `FormalisationGap.lean` / `ClosingTheGap.lean` define `functional`, `thermo`, `isometric`, and `qubit_superinformation` — yet **none** of the 12 `Marletto` modules test consistency against a single core model (`functional`, `thermo`, `isometric`, `inert`). Doing so would have immediately caught the `PossibleWithSideEffects` collapse (`¬ DistDisjoint functional`, `¬ DistDisjoint inert`)!
  - **Fix:** Reuse `ConstructorTheory.IsVariable`, `ConstructorTheory.cloneTask`, and `ConstructorTheory.single` from core (or move shared definitions into a common base module), and add model-consistency sanity checks on `functional`, `thermo`, and `isometric` in the style of `Models.lean`.

### 4.2 Unused Definitions, Structures, Fields, and Hypotheses
- **Unused declarations (11 defs/structures never referenced in any theorem):**
  - `Information.lean`: `SharpOn` (`L71`), `PossibleWithSideEffects.of_possible` (`L91`), `IsComputationMedium` (`L110`), `prodVar` (`L132`, only in unused `PrincipleIII`), `PrincipleII_Locality` (`L236`), `PrincipleIII_Interoperability` (`L242`), `IsMaximalVar` (`L358`).
  - `Life.lean`: `replicationTask` (`L58`), `selfReproTask` (`L64`), `ProgrammableConstructor` (`L97`).
  - `Probability.lean`: `GeneralizedMixture` (`L55`).
  - `Thermodynamics.lean`: `AdiabaticIsLike` (`L355`).
  - `Irreversibility.lean`: `ConstructorBasedIrreversible` (`L55`), `ApproxConstructorMetrics` (`L61`), `ApproxConstructorMetrics.relDet` (`L68`).
  - `Time.lean`: `StaticAttr` (`L111`, only in `NullConstructor.one_static`, never used in any proof).
  - `WorkExtraction.lean`: `ApplyToRegs13` (`L68`) and `work_two_step_cycle` (`L83`) are orphaned (never called by `work_n_copy_generation` or `work_variable_distinguishable`).
- **Unused structure fields & theorem hypotheses (major examples):**
  - `Life.lean`: `ReplicatorVehicle.recipes_info` (`L154`) unused.
  - `Probability.lean`: `XPredictor.M`, `XPredictor.b_y` unused; `XPartitionOfUnity.perm_equivariant` unused; `GameValuation.val_const`, `GameValuation.val_relabel_eq` unused.
  - `QuantiseEverything.lean`: `HybridCoupling.Z_obs`, `HybridCoupling.X_obs` unused.
  - `WorkExtraction.lean`: `WorkMedium2009.eq2_possible` unused in `work_n_copy_generation` and `work_variable_distinguishable`.
  - `SzilardErasure.lean`: `ha, hb` unused in `sigmaN_convex` base case (`L104`).
  - `Time.lean`: `TimerFamily.lt_implies_shorter`, `TimerFamily.dur_pos`, `TimerDynamics.attr`, `TimerDynamics.step_possible` all unused; `C : Timer Θ I` unused (except type `C.S`) in `identical_timers_synchrony`; `F.timer, Θ, I, P` unused in `dynamics_rate_unique`.
- **Unused / gratuitous module imports:**
  - `Irreversibility.lean:8-9`: imports `Thermodynamics` (opens `Information`) and `Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds`, using nothing from any of them.
  - `SzilardErasure.lean:8`: imports and opens `Irreversibility`, using nothing from it.
  - `LocalityBMV.lean:8`: imports `WitnessBeyondQT` and opens `Task, Theory, Information, WitnessBeyondQT`, using nothing from them.
  - `TestsOfCT.lean:9-12`: imports `Information`, `Thermodynamics`, `WitnessBeyondQT`, `Time`, using nothing from any of those four modules.
- **Ghost / nonexistent declarations cited in module docstrings (8 total):**
  - `Information.lean:35`: `support_sub_doubleBar`
  - `Life.lean:36`: `qubitRV_involution`
  - `Thermodynamics.lean:21, 29-35`: `isLike_equivalence`, `isLike_iff_serialIsLike`, `QuasiHeatMedium`, `HeatMedium`
  - `WitnessBeyondQT.lean:20, 32, 34`: `LocalityStateModel`, `witness_cond2_incompatible_with_T`, `witness_cond3_joint_distinguishability`
  - `WorkExtraction.lean:28`: `energy_class_equiv`
  - `SzilardErasure.lean:30`: `sigmaOne_convex`
  - `LocalityBMV.lean:22, 31`: `SatisfiesMicrocausality`, `nonlocal_classical_entanglement`
- **Trivially true / tautological audited theorems (counted in the 89 `#print axioms` audit):**
  - `Information.lean`: `locally_inaccessible_info` (4-line propositional tautology returning `hGlobal`), `no_joint_sharpness` (set disjointness), `measurement_perturbation` (1-line wrapper on bespoke axiom).
  - `Life.lean`: `appearanceOfDesign_additive` (`rfl`), `non_elementary_needs_non_generic` (2-line contrapositive).
  - `Probability.lean`: `post_measurement_not_dist` (1-line modus tollens), `equal_weight_half_of_R1_R2` (`a + a = 1`), `val_reflection` (`a + b = 0 → a = -b`), `val_zero_of_reflection_invariant` (`a = -b → a = b → b = 0`), `born_rule_rational_general` (`Finset.sum_fiberwise / n`).
  - `Thermodynamics.lean`: `isLike_trichotomy` (propositional tautology), `energy_bounded_of_conservation` (vacuous modus ponens).
  - `LocalityBMV.lean`: `ctLocality_iff_noSignalling_of_faithful` (`f x = f y ↔ x = y`), `microcausality_implies_ctLocality` (`rw`), `nonlocal_classical_mediator_countermodel` (`rfl` on Boolean `xor`).
  - `Time.lean`: `sameDuration_equivalence`, `shorterDuration_irrefl`, `shorterDuration_asymm`, `identical_timers_synchrony` (all 1–3 line pullbacks/contrapositives of baked-in hypotheses).
- **Widespread invented theorem/claim/axiom numbering:** `1405.5563`, `1407.0681`, `1507.03287`, `1608.02625`, `2009.14649`, and `2205.11310` do **not** have the numbered "Theorem 1–9", "Theorem 8.1–8.9", "Claim 3.1–3.2", "ND1–ND2", "Lemma 1", or "Proposition 5" labels cited in the Lean docstrings and `MAPPING.md`.

---

## 5. Was Excluding `1707.06036` Justified? (Focus 5)

**Verdict: YES — justified under a strict constructor-theory-only scope (with one constructive nuance).**

Direct verification of `/workspace/ct-marletto/papers/1707.06036.{txt,pdf}` (*Gravitationally-induced entanglement between two massive particles is sufficient evidence of quantum effects in gravity*, PRL 119, 240402, 2017) confirms every factual claim in `MAPPING.md:41`:
1. **Zero constructor-theory vocabulary:** The paper contains zero occurrences of `constructor`, `substrate`, `superinfo`, `interoperab`, `attribute`, or `information variable`.
2. **Strictly quantum formalism:** Page 2's proof uses Pauli operators `q̂^(i)`, classical bit `q_z^(C) = I_{12} ⊗ σ_z`, bipartite density operator `ρ = (1/4)(I_{12,c} + r·q̂^(i) + s_z q_z^(C) + t·q̂^(i) q_z^(C))`, and separability. Pages 3–4 give a Mach-Zehnder interferometry proposal; pages 4–6 (SI) give a linearised quantum-gravity coherent-state model.
3. **Explicitly confirmed by Marletto & Vedral in `2003.07974` (p. 1 col. 1–2):** Referring to `1707.06036` (ref. [2]), they write: *"That argument, though, was still expressed via density operators, which are rooted in quantum theory. Here we provide a far more general argument, based on information-theoretic principles and the principle of locality only."*

**Nuance:** Page 2 of `1707.06036` is essentially the same density-operator separability proof restated in `2411.01285` §2 eqs. (1)–(4). Properly formalizing `2411.01285` §2 eqs. (1)–(4) in `LocalityBMV.lean` (fixing Critical Finding 3.1 there) will automatically capture the theoretical theorem of `1707.06036` p. 2 while keeping the CT-only inclusion criterion intact.

---

## 6. Overall Verdict & Prioritized Fix Plan

**Overall Verdict:** **Do not treat PR #12 as a faithful or sound formalization of Marletto's constructor theory papers in its current state.** While `lake build` is clean and ~15–20 declarations (especially in `SzilardErasure.lean`, parts of `Thermodynamics.lean`, `Life.lean`'s orthogonality theorem, `WorkExtraction.lean`'s 2-step cycle, `Probability.lean`'s 2-outcome Born rule, and `Information.lean`'s `bar` algebra) represent genuine formal mathematics, the foundational CTI definition `PossibleWithSideEffects` renders much of the stack unconditionally inconsistent/vacuous, four additional hypotheses are logically or physically unsound, and a large majority of the 89 audited theorems are circular wrappers or disconnected tautologies misrepresented by `MAPPING.md`.

### Prioritized List of Fixes

1. **P0 — Fix the catastrophic `PossibleWithSideEffects` & `Dist` emptiness bugs (`Information.lean:80, 154-166`) and add non-vacuity model tests:**
   - Require nonempty side-effect input/output attributes `(g, h)` in `PossibleWithSideEffects` and nonempty remainders in `Dist`/`IsDistinguishable`.
   - Reuse core `IsVariable`, `cloneTask`, `single` to eliminate collisions with `CTRestatement.lean`.
   - Add a `Marletto/Models.lean` sanity-check file exhibiting concrete models (`functional` and a finite qubit isometric model) proving `DistDisjoint`, `IsInfoMedium`, `IsSuperinfoMedium`, `HybridCoupling`, `EntanglementWitnessSetup`, and `NonClassical` are all **non-empty / jointly consistent**.
2. **P0 — Fix the four other unsound / inconsistent hypotheses:**
   - `WorkExtraction.lean:212` (`AsymptoticDistPrinciple`): add `.Nonempty` on `w₀, p₁, p₂` (and `WorkMedium2009`).
   - `Thermodynamics.lean:417` (`ConditionalComposition`): add output distinguishability `Dist Θ b₁ b₂` (still proves `kelvin_second_law`).
   - `Thermodynamics.lean:276` (`WorkPair`): tie to a genuine work medium satisfying Condition 2c so entropic attributes are excluded.
   - `Probability.lean:92` (`XPredictor`) & `Time.lean:224` (`IdenticalIsolationSynchrony`) & `LocalityBMV.lean:74` (`IsFaithfulObs`): fix the classical `X_y = ∅` bug, weaken `y₁ = y₂` to `¬ Disjoint y₁ y₂`, and remove the false `Function.Injective obsB` misattribution.
3. **P1 — Complete the two flagged limit audits cleanly (`Irreversibility.lean`, `SzilardErasure.lean`):**
   - In `Irreversibility.lean`: instantiate `ApproxConstructorMetrics` for the homogenizer, prove fidelity-error convergence `ε_N → 0` (eqs. (10)–(11)), connect `homogenizer_fixed_N_iterated_limit_diverges` to `M.relDet N n`, and add the exact 3-regime theorem for $S_N(\infty) = 2^{-N}$. Fix `MAPPING.md:203` (only eq. (12) fails, not eq. (13)).
   - In `SzilardErasure.lean`: generalize `errPM/robPM/relDetPM` to all `N ≥ 1, n ≥ 1`, extend `erasure_single_use_asymmetry` to all `n ≥ 1`, prove `1/2 ≤ betaPM p N N` for `1/2 ≤ p < 1` to derive the actual refutation `¬ Tendsto (fun N => relDetPM p N N) atTop (nhds 0)`, and restrict `ExactConstructorModel` to a convex `states` set instantiated by CNOT.
4. **P1 — Replace circular "conclusion-in-structure" proofs with genuine task-level derivations:**
   - `WorkExtraction.lean`: wire `work_two_step_cycle` into `work_n_copy_generation` (replacing `hLiftStep`) and wire `work_variable_distinguishable` into `DeterministicWorkExtraction`.
   - `Information.lean`: formalize Principle VIII over measurers + Fig. 1 proof, prove `support_sub_doubleBar`, derive `Disjoint k (ψ x)` in §8.6, and formalize real task compositions in §8.7 and §8.9.
   - `QuantiseEverything.lean` & `WitnessBeyondQT.lean`: formalize `M_Z, M_T` (eq. (4)) and `T_M, T_E, T₁, T₂` (eqs. (8)–(11)) as actual `Task`s, and fix `NonClassical` (maximality of `T`, `∀` in Cond. 1, `S₂` in Cond. 3).
   - `LocalityBMV.lean`: formalize eq. (6) `[Q_A, Q_B] = 0` and §2 eqs. (1)–(4) in matrix form instead of Boolean `xor` / `f × id`.
   - `TestsOfCT.lean`: formalize App. A.2 eq. (6) as the 1-step preimage `V_T_submodule t U SX (OutSub W_T)` alongside `sSup` and add `W ≠ ⊥`.
5. **P2 — Fix `Probability.lean`, `Thermodynamics.lean`, `Life.lean`, and `Time.lean` trivializations & dead code:**
   - Fix `XPartitionOfUnity.perm_equivariant`, `GameValuation` (composite additivity P4b, genuine P4a, P5, derived P6), `born_rule_equal_n` (without pointwise linearity), `isLike_trichotomy` (on `IsLike` classes), `energy_bounded_of_conservation`, `qubitCopy`/`qubitBuild` conditioning, and `Time.lean`'s circular `TimerFamily`/`TimerDynamics`.
6. **P2 — Clean up docstrings, dead definitions/imports, and `docs/marletto-papers/MAPPING.md`:**
   - Remove all 11+ dead definitions and unused module imports, delete all 8 ghost docstring references, strip all fabricated theorem/claim/axiom numbers, correct `Life.lean`'s p. 23 citation, and make `MAPPING.md` honestly distinguish genuinely proved theorems from axiomatized interfaces and Lean-side auxiliary lemmas.

---

## Verification note (QG PM, 24 Dec 2026)

Checked independently before filing:

- `PossibleWithSideEffects Θ A := ∃ E T, Θ.Possible (A ⊗ T)` (`Information.lean:80-81`), and `A ⊗ empty E = empty (S × E)` (`Algebra.lean:77-79`). The empty task is possible on any substrate that has a constructor (`Possibility.lean:79-83`). So whenever the product substrate `S × E` has a constructor, every task `A` on `S` is "possible with side-effects". The collapse is real.
- One wording caveat: the collapse needs a constructor on the product `S × E`, not merely on some substrate. Inside theorems that assume an information variable or a clonable variable, that constructor is supplied by the hypothesis itself, so those theorems are still affected.
- The other findings in this review were not independently re-checked line by line.
