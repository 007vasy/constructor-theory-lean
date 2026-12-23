/-
Copyright (c) 2026 ben. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ben
-/
module

public import ConstructorTheory.Marletto.Information

/-!
# Why We Need to Quantise Everything, Including Gravity (Marletto & Vedral, arXiv:1703.04325)

Formalization of Chiara Marletto and Vlatko Vedral, *Why we need to quantise everything,
including gravity*, npj Quantum Information 3 (2017), 29 (`arXiv:1703.04325v1`).

The main proof (pp. 2–4) is formulated purely within the Constructor Theory of Information
(`1405.5563`): any classical information medium `S_C` coupled to a superinformation medium
`S_Q` via a copy-like measurement interaction (where every `Z`-measurer also distinguishes
`X`) must itself possess a second complementary information observable `R`, making `S_C` a
superinformation medium and contradicting classicality.

## Contents
- `IsClassicalSector`: information medium where the union of all information observables is
  an information observable (p. 2, col. 2).
- `HybridCoupling`: formalizes Steps 1–4 of pp. 3–4 (measurer `M_Z` on `S_Q × S_C`, action
  on `X`-sharp inputs producing `p₊, p₋`, CNOT-like measurer `M_T` eq. (4) disentangling
  into `(z₁, r₁)` and `(z₁, r₂)`, and the distinguishing-measurer property).
- `induced_disjoint_from_T` (Step 5.1): `r₁, r₂` are disjoint from `t₁, t₂`.
- `induced_not_dist_from_T` (Step 5.2): `r₁, r₂` are not distinguishable from `t₁, t₂`.
- `hybrid_classical_must_be_superinfo` (Main Theorem, pp. 3–4): `S_C` is a superinformation
  medium with complementary information observables `T = {t₁, t₂}` and `R = {r₁, r₂}`, hence
  cannot be a classical sector.
-/

@[expose] public section

namespace ConstructorTheory.Marletto.QuantiseEverything

open ConstructorTheory
open ConstructorTheory.Task
open ConstructorTheory.Theory
open ConstructorTheory.Marletto.Information

/-! ## Classical sector definition (p. 2, col. 2) -/

/-- A classical sector (`1703.04325`, p. 2, col. 2): an information medium `S_C` with a
maximal binary information observable `T = {t₁, t₂}` such that the union of `T` with any
other information observable `R` of `S_C` (disjoint from `T`) is still an information
observable — equivalently, `S_C` is NOT a superinformation medium. -/
def IsClassicalSector (Θ : Theory) (M : MeasurementConsistency Θ) (S_C : Substrate) : Prop :=
  IsInfoMedium Θ S_C ∧ ¬ IsSuperinfoMedium Θ M S_C

/-! ## Hybrid classical–quantum coupling (Steps 1–4, pp. 3–4, eq. (4)) -/

/-- Setup of the hybrid coupling argument (`1703.04325`, pp. 3–4, eq. (4), Fig. 1):
- `S_Q` is a superinformation medium with binary complementary information observables
  `Z = {z₁, z₂}` and `X = {x₁, x₂}` (with `x_i` disjoint from and indistinguishable from `z_j`).
- `S_C` is an information medium with binary information observable `T = {t₁, t₂}`.
- Step 1–2: Interoperability yields a `Z`-measurer `M_Z` mapping `(z₁, t₁) → (z₁, t₁)`,
  `(z₂, t₁) → (z₂, t₂)`, and mapping `(x₁, t₁) → p₊`, `(x₂, t₁) → p₋`.
- Step 3–4: Composing `M_Z` with the CNOT-like `T`-measurer `M_T` (eq. (4)) maps
  `(x₁, t₁) → (z₁, r₁)` and `(x₂, t₁) → (z₁, r₂)`, defining `R = {r₁, r₂}` on `S_C`.
- Measurer sharpness property & backward pullback of distinguishability along `M_T ∘ M_Z`.
- Distinguishing-measurer property (p. 3 col. 1, Fig. 1): because `M_T ∘ M_Z` is a valid
  `Z`-measurer (sending `z₁, z₂` with fixed `t₁` to `(z₁, t₁), (z₁, t₂)`), it also
  distinguishes `X`, making `R = {r₁, r₂}` an information observable of `S_C`. -/
structure HybridCoupling (Θ : Theory) (M : MeasurementConsistency Θ)
    (S_Q S_C : Substrate) where
  z₁ : Attribute S_Q
  z₂ : Attribute S_Q
  x₁ : Attribute S_Q
  x₂ : Attribute S_Q
  t₁ : Attribute S_C
  t₂ : Attribute S_C
  r₁ : Attribute S_C
  r₂ : Attribute S_C
  Z_obs : IsInfoObservable Θ M {z₁, z₂}
  X_obs : IsInfoObservable Θ M {x₁, x₂}
  T_obs : IsInfoObservable Θ M {t₁, t₂}
  /-- `X` and `Z` are complementary on `S_Q`: disjoint and pairwise indistinguishable. -/
  XZ_disj : ∀ x ∈ ({x₁, x₂} : Set (Attribute S_Q)),
    ∀ z ∈ ({z₁, z₂} : Set (Attribute S_Q)), Disjoint x z
  XZ_not_dist : ∀ x ∈ ({x₁, x₂} : Set (Attribute S_Q)),
    ∀ z ∈ ({z₁, z₂} : Set (Attribute S_Q)), ¬ Dist Θ x z
  /-- Measurer sharpness property (Step 5.1, p. 3 col. 2): if `r_i` overlapped `t_j`,
  then by sharpness of the `Z`-measurer `M_T ∘ M_Z`, some state in `x_i` would belong to `z_j`. -/
  sharpness_pullback :
    ∀ (i j : Bool),
      let xi := if i then x₁ else x₂
      let zj := if j then z₁ else z₂
      let ri := if i then r₁ else r₂
      let tj := if j then t₁ else t₂
      (ri ∩ tj).Nonempty → (xi ∩ zj).Nonempty
  /-- Distinguishability pullback along `M_T ∘ M_Z` (Step 5.2, p. 3 col. 2): if `r_i`
  were distinguishable from `t_j`, composing `M_T ∘ M_Z` with that distinguisher would
  distinguish `x_i` from `z_j`. -/
  dist_pullback :
    ∀ (i j : Bool),
      let xi := if i then x₁ else x₂
      let zj := if j then z₁ else z₂
      let ri := if i then r₁ else r₂
      let tj := if j then t₁ else t₂
      Dist Θ ri tj → Dist Θ xi zj
  /-- Distinguishing-measurer property (Step 6, p. 3 col. 2 – p. 4 col. 1, Fig. 1):
  since `M_T ∘ M_Z` is a measurer of `Z`, it also distinguishes `X`, forcing
  `R = {r₁, r₂}` to be an information observable on `S_C`. -/
  R_info_obs : IsInfoObservable Θ M {r₁, r₂}

/-! ## Main Theorem and Steps 5–6 (pp. 3–4) -/

/-- Step 5.1 (`1703.04325`, p. 3, col. 2): Each induced attribute `r ∈ {r₁, r₂}` is
disjoint from each classical attribute `t ∈ {t₁, t₂}`. -/
theorem induced_disjoint_from_T {Θ : Theory} {M : MeasurementConsistency Θ}
    {S_Q S_C : Substrate} (H : HybridCoupling Θ M S_Q S_C) :
    ∀ r ∈ ({H.r₁, H.r₂} : Set (Attribute S_C)),
    ∀ t ∈ ({H.t₁, H.t₂} : Set (Attribute S_C)), Disjoint r t := by
  have hAux : ∀ (i j : Bool),
      Disjoint (if i then H.r₁ else H.r₂) (if j then H.t₁ else H.t₂) := by
    intro i j
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra hne
    have hInter : ((if i then H.r₁ else H.r₂) ∩ (if j then H.t₁ else H.t₂)).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr hne
    have hXZ := H.sharpness_pullback i j hInter
    have hxi : (if i then H.x₁ else H.x₂) ∈ ({H.x₁, H.x₂} : Set (Attribute S_Q)) := by
      cases i <;> simp
    have hzj : (if j then H.z₁ else H.z₂) ∈ ({H.z₁, H.z₂} : Set (Attribute S_Q)) := by
      cases j <;> simp
    rcases hXZ with ⟨q, hqx, hqz⟩
    exact Set.disjoint_left.mp (H.XZ_disj _ hxi _ hzj) hqx hqz
  intro r hr t ht
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr ht
  rcases hr with rfl | rfl <;> rcases ht with rfl | rfl
  · exact hAux true true
  · exact hAux true false
  · exact hAux false true
  · exact hAux false false

/-- Step 5.2 (`1703.04325`, p. 3, col. 2): Each induced attribute `r ∈ {r₁, r₂}` is
indistinguishable from each classical attribute `t ∈ {t₁, t₂}` (`¬ Dist Θ r t`). -/
theorem induced_not_dist_from_T {Θ : Theory} {M : MeasurementConsistency Θ}
    {S_Q S_C : Substrate} (H : HybridCoupling Θ M S_Q S_C) :
    ∀ r ∈ ({H.r₁, H.r₂} : Set (Attribute S_C)),
    ∀ t ∈ ({H.t₁, H.t₂} : Set (Attribute S_C)), ¬ Dist Θ r t := by
  have hAux : ∀ (i j : Bool),
      ¬ Dist Θ (if i then H.r₁ else H.r₂) (if j then H.t₁ else H.t₂) := by
    intro i j hDist
    have hXZ := H.dist_pullback i j hDist
    have hxi : (if i then H.x₁ else H.x₂) ∈ ({H.x₁, H.x₂} : Set (Attribute S_Q)) := by
      cases i <;> simp
    have hzj : (if j then H.z₁ else H.z₂) ∈ ({H.z₁, H.z₂} : Set (Attribute S_Q)) := by
      cases j <;> simp
    exact H.XZ_not_dist _ hxi _ hzj hXZ
  intro r hr t ht
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr ht
  rcases hr with rfl | rfl <;> rcases ht with rfl | rfl
  · exact hAux true true
  · exact hAux true false
  · exact hAux false true
  · exact hAux false false

/-- Main Theorem (`1703.04325`, pp. 3–4 — Quantisation of the Classical Sector):
Under a `HybridCoupling` between a superinformation medium `S_Q` and an information
medium `S_C`, the union `T ∪ R` cannot be an information observable (since `r₁` and `t₁`
are distinct yet indistinguishable), so `S_C` must be a superinformation medium — and
therefore cannot be a classical sector. -/
theorem hybrid_classical_must_be_superinfo {Θ : Theory} {M : MeasurementConsistency Θ}
    {S_Q S_C : Substrate} (H : HybridCoupling Θ M S_Q S_C) :
    IsSuperinfoMedium Θ M S_C ∧ ¬ IsClassicalSector Θ M S_C := by
  have hDisjTR : ∀ t ∈ ({H.t₁, H.t₂} : Set (Attribute S_C)),
      ∀ r ∈ ({H.r₁, H.r₂} : Set (Attribute S_C)), Disjoint t r :=
    fun t ht r hr => (induced_disjoint_from_T H r hr t ht).symm
  have hNotUnion : ¬ IsInfoObservable Θ M ({H.t₁, H.t₂} ∪ {H.r₁, H.r₂}) := by
    intro hUnion
    have ht₁ : H.t₁ ∈ ({H.t₁, H.t₂} : Set (Attribute S_C)) ∪ {H.r₁, H.r₂} :=
      Or.inl (Set.mem_insert _ _)
    have hr₁ : H.r₁ ∈ ({H.t₁, H.t₂} : Set (Attribute S_C)) ∪ {H.r₁, H.r₂} :=
      Or.inr (Set.mem_insert _ _)
    have hne : H.r₁ ≠ H.t₁ := by
      intro heq
      have hne_r₁ : H.r₁.Nonempty := H.R_info_obs.1.1.2.1 H.r₁ (Set.mem_insert _ _)
      rcases hne_r₁ with ⟨c, hc⟩
      have hd := induced_disjoint_from_T H H.r₁ (Set.mem_insert _ _) H.t₁ (Set.mem_insert _ _)
      exact Set.disjoint_left.mp hd hc (heq ▸ hc)
    have hDist : Dist Θ H.r₁ H.t₁ :=
      hUnion.1.isDistinguishable.dist_of_ne hr₁ ht₁ hne
    exact induced_not_dist_from_T H H.r₁ (Set.mem_insert _ _) H.t₁ (Set.mem_insert _ _) hDist
  have hSuper : IsSuperinfoMedium Θ M S_C :=
    ⟨{H.t₁, H.t₂}, {H.r₁, H.r₂}, H.T_obs, H.R_info_obs, hDisjTR, hNotUnion⟩
  exact ⟨hSuper, fun hClass => hClass.2 hSuper⟩

#print axioms induced_disjoint_from_T
#print axioms induced_not_dist_from_T
#print axioms hybrid_classical_must_be_superinfo

end ConstructorTheory.Marletto.QuantiseEverything
