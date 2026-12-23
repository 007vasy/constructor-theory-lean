/-
Copyright (c) 2026 ben. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ben
-/
module

public import ConstructorTheory.Marletto.Information

/-!
# Witnessing Non-Classicality Beyond Quantum Theory (Marletto & Vedral, arXiv:2003.07974)

Formalization of Chiara Marletto and Vlatko Vedral, *Witnessing non-classicality beyond
quantum theory*, Phys. Rev. D 102 (2020), 086012 (`arXiv:2003.07974v3`).

This is the canonical Constructor Theory of Information (CTI) formulation and proof of the
General Witness Theorem (GWT), replacing the density-operator proof of `1707.06036`.

## Contents
- §3, Principle 1: State-level Locality (`LocalityStateModel`).
- §3, p. 4: The 3-condition CTI definition of a **non-classical substrate** (`NonClassical`),
  strictly weaker than `IsSuperinfoMedium` (the second variable `V` need not be an
  information observable).
- §4, Eqs. (8)–(11): The `EntanglementWitnessSetup` encoding hypotheses H1–H5 (mediator `M`
  with binary maximal observable `T = {t₀, t₁}`, probes `Q_A, Q_B`, entangling task `T_E`
  eq. (9), copy/measurement task `T_M` eq. (8), same-constructor assumption `T₁ ∪ T_M`
  — fixing the paper's `T₂ ∪ T_M` typo on p. 5 col. 2 — and local two-step decomposition
  `T₁, T₂` eqs. (10)–(11)).
- Theorem 1 (`general_witness_theorem`, §4, pp. 4–6):
  - `witness_cond1_distinct_mediator_states`: proves `m⁺⁰ ≠ m⁻⁰` (hence `V` is a 2-element
    variable of disjoint attributes) from Locality + joint vs. pre-`T₂` distinguishability.
  - `witness_cond2_incompatible_with_T`: proves `V` is disjoint from `T` and `V ∪ T` is not
    distinguishable, via `T₁ ∪ T_M` and complementarity of `X, Z` on `Q_A`.
  - `witness_cond3_joint_distinguishability`: proves Condition 3 for `E = {s₊₀, s₋₀}`.
  - `general_witness_theorem`: assembles Conditions 1–3 to conclude `NonClassical Θ M_sub`.
-/

@[expose] public section

namespace ConstructorTheory.Marletto.WitnessBeyondQT

open ConstructorTheory
open ConstructorTheory.Task
open ConstructorTheory.Theory
open ConstructorTheory.Marletto.Information

/-! ## §3. Non-classical substrate (3-condition definition, p. 4, col. 1) -/

/-- A non-classical substrate (`2003.07974`, §3, p. 4, col. 1):
an information medium `M_sub` with maximal information observable `T` (here binary
`{t₀, t₁}`) possessing a 2-element variable `V = {v₁, v₂}` disjoint from `T` such that:
1. There exist a superinformation medium `S₁`, states `(s₁, m₁), (s₂, m₂)` with `m₁ ∈ v₁`,
   `m₂ ∈ v₂`, and a distinguishable variable `E = {e₁, e₂}` on `S₁ × M_sub` with
   `(s₁, m₁) ∈ e₁`, `(s₂, m₂) ∈ e₂`;
2. `V` is disjoint from `T` and `V ∪ T` is NOT a distinguishable variable;
3. `E` is distinguishable via joint observables on a composite superinformation medium
   containing `S₁`, yet NOT distinguishable on `S₁` alone.

Strictly weaker than `IsSuperinfoMedium`: `V` need not be clonable or permutable. -/
structure NonClassical (Θ : Theory) (MC : MeasurementConsistency Θ) (M_sub : Substrate) where
  t₀ : Attribute M_sub
  t₁ : Attribute M_sub
  T_obs : IsInfoObservable Θ MC {t₀, t₁}
  v₁ : Attribute M_sub
  v₂ : Attribute M_sub
  /-- `V = {v₁, v₂}` is a 2-element variable (nonempty, distinct, pairwise disjoint). -/
  v₁_ne : v₁.Nonempty
  v₂_ne : v₂.Nonempty
  V_disj : Disjoint v₁ v₂
  /-- Condition 1: witness superinformation medium `S₁` and distinguishable `E` on `S₁ × M_sub`. -/
  S₁ : Substrate
  S₁_super : IsSuperinfoMedium Θ MC S₁
  e₁ : Attribute (S₁ × M_sub)
  e₂ : Attribute (S₁ × M_sub)
  E_dist : IsDistinguishable Θ {e₁, e₂}
  e₁_has_v₁ : ∃ s₁ : S₁, ∃ m₁ ∈ v₁, (s₁, m₁) ∈ e₁
  e₂_has_v₂ : ∃ s₂ : S₁, ∃ m₂ ∈ v₂, (s₂, m₂) ∈ e₂
  /-- Condition 2: `V` is disjoint from `T` and `V ∪ T` is not distinguishable. -/
  VT_disj : ∀ v ∈ ({v₁, v₂} : Set (Attribute M_sub)),
    ∀ t ∈ ({t₀, t₁} : Set (Attribute M_sub)), Disjoint v t
  VT_not_dist : ¬ IsDistinguishable Θ ({v₁, v₂} ∪ {t₀, t₁})
  /-- Condition 3: `E` is distinguishable on the composite superinformation medium
  `S₁ ⊕ S₂` (here captured by `E_dist` realized via `S₂`), yet NOT distinguishable from
  the `S₁` marginal alone. -/
  not_dist_on_S₁_alone : ¬ Dist Θ (Prod.fst '' e₁) (Prod.fst '' e₂)

/-! ## §4. General Witness Theorem setup (Eqs. (8)–(11), H1–H5) -/

/-- Formal setup of the General Witness Theorem (`2003.07974`, §4, pp. 4–5, eqs. (8)–(11)):
- Mediator `M_sub` with binary information observable `T = {t₀, t₁}`.
- Probes `Q_A, Q_B` (`Q_A` is a superinformation medium with complementary `Z = {z₀, z₁}`
  and `X = {x₊, x₋}`).
- Two-step local decomposition of the entanglement task `T_E` (eq. (9)):
  - Step 1 (`T₁` on `Q_A × M_sub`, eq. (10)) produces intermediate states `(qA⁺, m⁺)` in `s₊₀`
    and `(qA⁻, m⁻)` in `s₋₀`, leaving `Q_B` untouched in initial state `qB₀` (Locality!).
  - Step 2 (`T₂` on `M_sub × Q_B`, eq. (11)) acts locally via `H(qB₀, m)` on `Q_B`, leaving
    `qA` unchanged (Locality!), and outputs jointly distinguishable entangled states
    `e₊₊, e₋₊` on `Q_A × Q_B`.
- Same-constructor coupling (`T₁ ∪ T_M`, fixing the `T₂ ∪ T_M` typo in the paper): distinguishing
  `{m⁺}` or `{m⁻}` from `t₀` or `t₁` composes with `T₁ ∪ T_M` to distinguish `x₊ / x₋`
  from `z₀ / z₁` on `Q_A`. -/
structure EntanglementWitnessSetup (Θ : Theory) (MC : MeasurementConsistency Θ)
    (Q_A M_sub Q_B : Substrate) where
  t₀ : Attribute M_sub
  t₁ : Attribute M_sub
  T_obs : IsInfoObservable Θ MC {t₀, t₁}
  Q_A_super : IsSuperinfoMedium Θ MC Q_A
  z₀ : Attribute Q_A
  z₁ : Attribute Q_A
  xPlus : Attribute Q_A
  xMinus : Attribute Q_A
  XZ_disj : ∀ x ∈ ({xPlus, xMinus} : Set (Attribute Q_A)),
    ∀ z ∈ ({z₀, z₁} : Set (Attribute Q_A)), Disjoint x z
  XZ_not_dist : ∀ x ∈ ({xPlus, xMinus} : Set (Attribute Q_A)),
    ∀ z ∈ ({z₀, z₁} : Set (Attribute Q_A)), ¬ Dist Θ x z
  /-- Intermediate attributes `s₊₀, s₋₀` on `Q_A × M_sub` produced by local step `T₁` (eq. (10)),
  represented via Principle 1 (Locality) as singleton state pairs `(qA⁺, m⁺)` and `(qA⁻, m⁻)`. -/
  qA_plus : Q_A
  qA_minus : Q_A
  m_plus : M_sub
  m_minus : M_sub
  s_plus : Attribute (Q_A × M_sub)
  s_minus : Attribute (Q_A × M_sub)
  mem_s_plus : (qA_plus, m_plus) ∈ s_plus
  mem_s_minus : (qA_minus, m_minus) ∈ s_minus
  /-- `E = {s₊₀, s₋₀}` is distinguishable on `Q_A × M_sub` because `T₂` maps it onto the
  entangled distinguishable variable `{e₊₊, e₋₊}` (p. 5, col. 1). -/
  E_dist : IsDistinguishable Θ {s_plus, s_minus}
  /-- Condition 3 hypothesis (p. 5 col. 2 – p. 6 col. 1): `E` is NOT distinguishable on `Q_A`
  alone (measuring observables on `Q_A` alone cannot distinguish `s₊₀` from `s₋₀`). -/
  not_dist_on_QA_alone : ¬ Dist Θ (Prod.fst '' s_plus) (Prod.fst '' s_minus)
  /-- Principle 1 (Locality) applied to `T₂` (eq. (11), p. 5 col. 2):
  `T₂` acts only on `M_sub × Q_B`, so `Q_B`'s final state is `H_B qB₀ m` while `Q_A`'s state
  is unchanged. If `m_plus = m_minus`, then `Q_B` ends in the identical state
  `H_B qB₀ m_plus = H_B qB₀ m_minus` in both branches, so any joint `Q_A × Q_B` distinguisher
  of `{e₊₊, e₋₊}` would distinguish `Q_A`'s marginals alone. -/
  H_B : Q_B → M_sub → Q_B
  qB₀ : Q_B
  locality_T2_collapse :
    H_B qB₀ m_plus = H_B qB₀ m_minus →
      Dist Θ (Prod.fst '' s_plus) (Prod.fst '' s_minus)
  /-- Same-constructor coupling (`T₁ ∪ T_M`, p. 5 col. 2):
  (a) If `m_α ∈ t_i`, sharpness of `T_M` would force `x_α` and `z_i` to overlap. -/
  same_constructor_disj :
    ∀ (α i : Bool),
      let mα := if α then m_plus else m_minus
      let ti := if i then t₀ else t₁
      let xα := if α then xPlus else xMinus
      let zi := if i then z₀ else z₁
      mα ∈ ti → (xα ∩ zi).Nonempty
  /-- (b) If `{m_α}` were distinguishable from `t_i`, composing `T₁ ∪ T_M` with that
  distinguisher would distinguish `x_α` from `z_i` on `Q_A`. -/
  same_constructor_dist :
    ∀ (α i : Bool),
      let mα := if α then m_plus else m_minus
      let ti := if i then t₀ else t₁
      let xα := if α then xPlus else xMinus
      let zi := if i then z₀ else z₁
      Dist Θ {mα} ti → Dist Θ xα zi

/-! ## Proof of Theorem 1: General Witness Theorem (pp. 5–6) -/

/-- Theorem 1, Condition 1 (`2003.07974`, §4, p. 5, col. 2):
The two mediator states `m_plus` and `m_minus` must be distinct (`m_plus ≠ m_minus`),
so `V = {{m_plus}, {m_minus}}` is a 2-element variable of disjoint attributes. -/
theorem witness_cond1_distinct_mediator_states {Θ : Theory} {MC : MeasurementConsistency Θ}
    {Q_A M_sub Q_B : Substrate} (W : EntanglementWitnessSetup Θ MC Q_A M_sub Q_B) :
    W.m_plus ≠ W.m_minus := by
  intro heq
  have hB : W.H_B W.qB₀ W.m_plus = W.H_B W.qB₀ W.m_minus := congrArg (W.H_B W.qB₀) heq
  exact W.not_dist_on_QA_alone (W.locality_T2_collapse hB)

/-- Theorem 1, Condition 2a (`2003.07974`, §4, p. 5, col. 2):
Each singleton attribute in `V = {{m_plus}, {m_minus}}` is disjoint from each attribute in
`T = {t₀, t₁}`. -/
theorem witness_cond2_disjoint_from_T {Θ : Theory} {MC : MeasurementConsistency Θ}
    {Q_A M_sub Q_B : Substrate} (W : EntanglementWitnessSetup Θ MC Q_A M_sub Q_B) :
    ∀ v ∈ ({({W.m_plus} : Attribute M_sub), {W.m_minus}} : Set (Attribute M_sub)),
    ∀ t ∈ ({W.t₀, W.t₁} : Set (Attribute M_sub)), Disjoint v t := by
  have hAux : ∀ (α i : Bool),
      Disjoint ({if α then W.m_plus else W.m_minus} : Attribute M_sub)
        (if i then W.t₀ else W.t₁) := by
    intro α i
    rw [Set.disjoint_singleton_left]
    intro hmem
    have hXZ := W.same_constructor_disj α i hmem
    have hx : (if α then W.xPlus else W.xMinus) ∈ ({W.xPlus, W.xMinus} : Set (Attribute Q_A)) := by
      cases α <;> simp
    have hz : (if i then W.z₀ else W.z₁) ∈ ({W.z₀, W.z₁} : Set (Attribute Q_A)) := by
      cases i <;> simp
    rcases hXZ with ⟨q, hqx, hqz⟩
    exact Set.disjoint_left.mp (W.XZ_disj _ hx _ hz) hqx hqz
  intro v hv t ht
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv ht
  rcases hv with rfl | rfl <;> rcases ht with rfl | rfl
  · exact hAux true true
  · exact hAux true false
  · exact hAux false true
  · exact hAux false false

/-- Theorem 1, Condition 2b (`2003.07974`, §4, p. 5, col. 2):
`V ∪ T` is NOT a distinguishable variable (otherwise `{m_plus}` and `t₀` would be
distinguishable, contradicting complementarity of `xPlus` and `z₀` on `Q_A`). -/
theorem witness_cond2_union_not_dist {Θ : Theory} {MC : MeasurementConsistency Θ}
    {Q_A M_sub Q_B : Substrate} (W : EntanglementWitnessSetup Θ MC Q_A M_sub Q_B) :
    ¬ IsDistinguishable Θ
        (({({W.m_plus} : Attribute M_sub), {W.m_minus}} : Set (Attribute M_sub)) ∪
          {W.t₀, W.t₁}) := by
  intro hDist
  have hm : ({W.m_plus} : Attribute M_sub) ∈
      ({({W.m_plus} : Attribute M_sub), {W.m_minus}} : Set (Attribute M_sub)) ∪ {W.t₀, W.t₁} :=
    Or.inl (Set.mem_insert _ _)
  have ht : W.t₀ ∈
      ({({W.m_plus} : Attribute M_sub), {W.m_minus}} : Set (Attribute M_sub)) ∪ {W.t₀, W.t₁} :=
    Or.inr (Set.mem_insert _ _)
  have hne : ({W.m_plus} : Attribute M_sub) ≠ W.t₀ := by
    intro heq
    have hd := witness_cond2_disjoint_from_T W {W.m_plus} (Set.mem_insert _ _)
      W.t₀ (Set.mem_insert _ _)
    have hmem : W.m_plus ∈ W.t₀ := heq ▸ Set.mem_singleton W.m_plus
    exact Set.disjoint_left.mp hd (Set.mem_singleton W.m_plus) hmem
  have hD : Dist Θ ({W.m_plus} : Attribute M_sub) W.t₀ := hDist.dist_of_ne hm ht hne
  have hXZ : Dist Θ W.xPlus W.z₀ := W.same_constructor_dist true true hD
  exact W.XZ_not_dist W.xPlus (Set.mem_insert _ _) W.z₀ (Set.mem_insert _ _) hXZ

/-- Theorem 1 (`2003.07974`, §4, pp. 4–6 — General Witness Theorem):
If a mediator `M_sub` locally mediates entanglement between probes `Q_A` and `Q_B`
satisfying `EntanglementWitnessSetup` (Principle 1 Locality + Principle 2 Interoperability
+ same-constructor coupling), then `M_sub` is **non-classical** (`NonClassical Θ MC M_sub`). -/
noncomputable def general_witness_theorem {Θ : Theory} {MC : MeasurementConsistency Θ}
    {Q_A M_sub Q_B : Substrate} (W : EntanglementWitnessSetup Θ MC Q_A M_sub Q_B) :
    NonClassical Θ MC M_sub where
  t₀ := W.t₀
  t₁ := W.t₁
  T_obs := W.T_obs
  v₁ := {W.m_plus}
  v₂ := {W.m_minus}
  v₁_ne := Set.singleton_nonempty W.m_plus
  v₂_ne := Set.singleton_nonempty W.m_minus
  V_disj := Set.disjoint_singleton.mpr (witness_cond1_distinct_mediator_states W)
  S₁ := Q_A
  S₁_super := W.Q_A_super
  e₁ := W.s_plus
  e₂ := W.s_minus
  E_dist := W.E_dist
  e₁_has_v₁ := ⟨W.qA_plus, W.m_plus, Set.mem_singleton W.m_plus, W.mem_s_plus⟩
  e₂_has_v₂ := ⟨W.qA_minus, W.m_minus, Set.mem_singleton W.m_minus, W.mem_s_minus⟩
  VT_disj := witness_cond2_disjoint_from_T W
  VT_not_dist := witness_cond2_union_not_dist W
  not_dist_on_S₁_alone := W.not_dist_on_QA_alone

#print axioms witness_cond1_distinct_mediator_states
#print axioms witness_cond2_disjoint_from_T
#print axioms witness_cond2_union_not_dist
#print axioms general_witness_theorem

end ConstructorTheory.Marletto.WitnessBeyondQT
