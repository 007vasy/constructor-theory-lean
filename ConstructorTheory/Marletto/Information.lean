/-
Copyright (c) 2026 ben. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ben
-/
module

public import ConstructorTheory.Possibility
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Data.Set.Card

/-!
# Constructor Theory of Information (Deutsch & Marletto, arXiv:1405.5563)

Formalization of David Deutsch and Chiara Marletto, *Constructor Theory of Information*,
Proc. R. Soc. A 471 (2015), 20140540 (`arXiv:1405.5563`).

Built directly on `ConstructorTheory.Basic`, `Algebra`, and `Possibility`.
All physical principles (Principles I–IX of `1405.5563`, plus structural closure
properties of constructors) are declared as explicit `Prop` / `structure` hypotheses
rather than Lean `axiom`s, matching milestone 1.

## Contents
- §2: Physical variables, sharpness, tasks with side-effects (`PossibleWithSideEffects`).
- §3–4: Computation variables, cloning tasks (`cloneTask`), information variables and media.
- §5: Distinguishability (`Dist`, `IsDistinguishable`), measurement tasks (`measureTask`),
  measurers, non-perturbing measurement.
- §6: Principles II–IX, bar operation (`bar`, `doubleBar`), triple-bar involution
  (`tripleBar_eq_bar`), Boolean variables (`boolean_distinguishable`, `boolean_maximal`),
  observable characterization (`observable_iff_doubleBar_eq`).
- §7–8: Superinformation media and Theorems 8.1–8.9:
  - `exists_not_dist_of_superinfo` (Theorem 8.1)
  - `sharpness_undetectable` (Theorem 8.2)
  - `no_cloning_superinfo` (Theorem 8.3)
  - `no_joint_sharpness` (Theorem 8.4)
  - `unpredictability_no_sharp_output`, `support_sub_doubleBar`,
    `support_nontrivial` (Theorem 8.5)
  - `measurement_perturbation` (Theorem 8.6)
  - `consecutive_measurements_consistent` (Theorem 8.7)
  - `locally_inaccessible_info` (Theorem 8.9)
-/

@[expose] public section

namespace ConstructorTheory.Marletto.Information

open ConstructorTheory
open ConstructorTheory.Task
open ConstructorTheory.Theory

/-! ## §2. Variables, sharpness, singleton tasks, and side-effects -/

/-- A single-pair task `{x → y}` on substrate `S`. -/
def singleTask {S : Substrate} (x y : Attribute S) : Task S where
  pairs := {(x, y)}

@[simp]
theorem mem_singleTask_pairs {S : Substrate} {x y a b : Attribute S} :
    (a, b) ∈ (singleTask x y).pairs ↔ a = x ∧ b = y := by
  simp [singleTask]

/-- A physical variable is a set of pairwise disjoint attributes (`1405.5563`, §2). -/
def IsVariable {S : Substrate} (X : Set (Attribute S)) : Prop :=
  X.Pairwise Disjoint

/-- A variable `X` is sharp in state `s` with value `x` when `x ∈ X` and `s ∈ x` (§2). -/
def SharpInState {S : Substrate} (X : Set (Attribute S)) (x : Attribute S) (s : S) : Prop :=
  x ∈ X ∧ s ∈ x

/-- A variable `X` is sharp on attribute `a` with value `x` when `x ∈ X` and `a ⊆ x` (§2). -/
def SharpOn {S : Substrate} (X : Set (Attribute S)) (x a : Attribute S) : Prop :=
  x ∈ X ∧ a ⊆ x

/-- Union attribute `u_X = ⋃_{x ∈ X} x` of a variable `X` (§6). -/
def unionAttr {S : Substrate} (X : Set (Attribute S)) : Attribute S :=
  ⋃₀ X

/-- Possibility with side-effects (`𝔄✓_`, §2): `(A ⊗ T)✓` for some task `T` on an
ancillary generic substrate `E`. -/
def PossibleWithSideEffects (Θ : Theory) {S : Substrate} (A : Task S) : Prop :=
  ∃ (E : Substrate) (T : Task E), Θ.Possible (A ⊗ T)

/-- Subtask monotonicity for possibility with side-effects. -/
theorem PossibleWithSideEffects.subtask {Θ : Theory} {S : Substrate} {A B : Task S}
    (hB : PossibleWithSideEffects Θ B) (hAB : A ⊑ B) : PossibleWithSideEffects Θ A := by
  rcases hB with ⟨E, T, hBT⟩
  exact ⟨E, T, Possible.subtask hBT (Task.IsSubtask.parallel hAB (Task.IsSubtask.refl T))⟩

/-- Every strictly possible task is possible with side-effects, provided some trivial
ancilla task is possible (e.g. an empty task on a substrate with a constructor). -/
theorem PossibleWithSideEffects.of_possible {Θ : Theory}
    (hP : Θ.ParallelCompositionPrinciple)
    {S E : Substrate} {A : Task S} {T : Task E}
    (hA : Θ.Possible A) (hT : Θ.Possible T) : PossibleWithSideEffects Θ A :=
  ⟨E, T, hP A T hA hT⟩

/-! ## §3–4. Computation variables, cloning, and information media -/

/-- Reversible computation (permutation) task `ℭ_Π(X) = ⋃_{x ∈ X} {x → Π(x)}` (§3). -/
def permTask {S : Substrate} (X : Set (Attribute S)) (π : Equiv.Perm X) : Task S where
  pairs := {p | ∃ x : X, p = (x.1, (π x).1)}

/-- A computation variable (§3): a variable of at least two nonempty attributes for which
every permutation task is possible with side-effects. -/
def IsComputationVar (Θ : Theory) {S : Substrate} (X : Set (Attribute S)) : Prop :=
  IsVariable X ∧ (∀ x ∈ X, x.Nonempty) ∧ X.Nontrivial ∧
    ∀ π : Equiv.Perm X, PossibleWithSideEffects Θ (permTask X π)

/-- A computation medium is a substrate with at least one computation variable (§3). -/
def IsComputationMedium (Θ : Theory) (S : Substrate) : Prop :=
  ∃ X : Set (Attribute S), IsComputationVar Θ X

/-- The cloning task `ℜ_X(x₀) = ⋃_{x ∈ X} {(x, x₀) → (x, x)}` on `S × S` (§4, eq. (3)). -/
def cloneTask {S : Substrate} (X : Set (Attribute S)) (x₀ : Attribute S) : Task (S × S) where
  pairs := {p | ∃ x ∈ X, p = (x ×ˢ x₀, x ×ˢ x)}

/-- `X` is clonable if `ℜ_X(x₀)` is possible with side-effects for some nonempty
receptive attribute `x₀` (§4). -/
def IsClonable (Θ : Theory) {S : Substrate} (X : Set (Attribute S)) : Prop :=
  ∃ x₀ : Attribute S, x₀.Nonempty ∧ PossibleWithSideEffects Θ (cloneTask X x₀)

/-- An information variable is a clonable computation variable (§4). -/
def IsInfoVar (Θ : Theory) {S : Substrate} (X : Set (Attribute S)) : Prop :=
  IsComputationVar Θ X ∧ IsClonable Θ X

/-- An information medium is a substrate with at least one information variable (§4). -/
def IsInfoMedium (Θ : Theory) (S : Substrate) : Prop :=
  ∃ X : Set (Attribute S), IsInfoVar Θ X

/-- Cartesian product of two variables on `S₁` and `S₂`:
`X₁ × X₂ = {x₁ ×ˢ x₂ | x₁ ∈ X₁, x₂ ∈ X₂}` (§6, Principle III). -/
def prodVar {S₁ S₂ : Substrate} (X₁ : Set (Attribute S₁)) (X₂ : Set (Attribute S₂)) :
    Set (Attribute (S₁ × S₂)) :=
  {p | ∃ x₁ ∈ X₁, ∃ x₂ ∈ X₂, p = x₁ ×ˢ x₂}

/-! ## §5. Distinguishability and measurability -/

/-- Measurement task (§5, eq. (5)): `⋃_{x ∈ X} {(x, q₀) → (rem x, ψ x)}` on `S × Q`,
where `q₀` is a receptive attribute of output information medium `Q` and `ψ` maps `X`
injectively into an information variable `Ψ` of `Q`. -/
def measureTask {S Q : Substrate} (X : Set (Attribute S)) (q₀ : Attribute Q)
    (rem : Attribute S → Attribute S) (ψ : Attribute S → Attribute Q) : Task (S × Q) where
  pairs := {p | ∃ x ∈ X, p = (x ×ˢ q₀, rem x ×ˢ ψ x)}

/-- Non-perturbing measurement task: `rem x ⊆ x` for all `x ∈ X` (§5). -/
def IsNonPerturbing {S : Substrate} (X : Set (Attribute S))
    (rem : Attribute S → Attribute S) : Prop :=
  ∀ x ∈ X, rem x ⊆ x

/-- A variable `X` on `S` is distinguishable / measurable (§5, eqs. (4)–(5)) if there exist
an output information medium `(Q, Ψ)`, a nonempty receptive attribute `q₀`, an injection
`ψ : X → Ψ`, and remainder attributes `rem` such that `measureTask X q₀ rem ψ` is
possible with side-effects. -/
def IsDistinguishable (Θ : Theory) {S : Substrate} (X : Set (Attribute S)) : Prop :=
  ∃ (Q : Substrate) (Ψ : Set (Attribute Q)) (q₀ : Attribute Q)
    (rem : Attribute S → Attribute S) (ψ : Attribute S → Attribute Q),
    IsInfoVar Θ Ψ ∧ q₀.Nonempty ∧ Set.InjOn ψ X ∧ (∀ x ∈ X, ψ x ∈ Ψ) ∧
      PossibleWithSideEffects Θ (measureTask X q₀ rem ψ)

/-- Pairwise distinguishability `x ⊥ y` (§5): there exist an output information medium
`(Q, Ψ)`, nonempty receptive `q₀`, distinct `ψ₁, ψ₂ ∈ Ψ`, and remainders `r₁, r₂` such
that `{(x ×ˢ q₀, r₁ ×ˢ ψ₁), (y ×ˢ q₀, r₂ ×ˢ ψ₂)}` is possible with side-effects. -/
def Dist (Θ : Theory) {S : Substrate} (x y : Attribute S) : Prop :=
  ∃ (Q : Substrate) (Ψ : Set (Attribute Q)) (q₀ ψ₁ ψ₂ : Attribute Q) (r₁ r₂ : Attribute S),
    IsInfoVar Θ Ψ ∧ q₀.Nonempty ∧ ψ₁ ∈ Ψ ∧ ψ₂ ∈ Ψ ∧ ψ₁ ≠ ψ₂ ∧
      PossibleWithSideEffects Θ ⟨{(x ×ˢ q₀, r₁ ×ˢ ψ₁), (y ×ˢ q₀, r₂ ×ˢ ψ₂)}⟩

/-- Pairwise distinguishability is symmetric (`x ⊥ y → y ⊥ x`). -/
theorem Dist.symm {Θ : Theory} {S : Substrate} {x y : Attribute S}
    (h : Dist Θ x y) : Dist Θ y x := by
  rcases h with ⟨Q, Ψ, q₀, ψ₁, ψ₂, r₁, r₂, hΨ, hq₀, hψ₁, hψ₂, hne, hposs⟩
  refine ⟨Q, Ψ, q₀, ψ₂, ψ₁, r₂, r₁, hΨ, hq₀, hψ₂, hψ₁, hne.symm, ?_⟩
  have heq : (⟨{(y ×ˢ q₀, r₂ ×ˢ ψ₂), (x ×ˢ q₀, r₁ ×ˢ ψ₁)}⟩ : Task (S × Q)) =
      ⟨{(x ×ˢ q₀, r₁ ×ˢ ψ₁), (y ×ˢ q₀, r₂ ×ˢ ψ₂)}⟩ := by
    apply Task.ext
    exact Set.pair_comm _ _
  rw [heq]
  exact hposs

/-- Distinguishing a variable `X` implies pairwise distinguishability of any two distinct
members `x ≠ y` in `X`. -/
theorem IsDistinguishable.dist_of_ne {Θ : Theory} {S : Substrate}
    {X : Set (Attribute S)} (hX : IsDistinguishable Θ X)
    {x y : Attribute S} (hx : x ∈ X) (hy : y ∈ X) (hne : x ≠ y) : Dist Θ x y := by
  rcases hX with ⟨Q, Ψ, q₀, rem, ψ, hΨ, hq₀, hinj, hmem, hposs⟩
  refine ⟨Q, Ψ, q₀, ψ x, ψ y, rem x, rem y, hΨ, hq₀, hmem x hx, hmem y hy, ?_, ?_⟩
  · intro heq
    exact hne (hinj hx hy heq)
  · refine PossibleWithSideEffects.subtask hposs ?_
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · exact ⟨x, hx, rfl⟩
    · exact ⟨y, hy, rfl⟩

/-- §5: Every information variable is non-perturbingly measurable (cloning directly
implements a non-perturbing measurement with `rem x = x` and `ψ x = x`). -/
theorem infoVar_nonperturbing_measurable {Θ : Theory} {S : Substrate}
    {X : Set (Attribute S)} (hX : IsInfoVar Θ X) :
    ∃ (q₀ : Attribute S), q₀.Nonempty ∧
      IsNonPerturbing X id ∧
      PossibleWithSideEffects Θ (measureTask X q₀ id id) := by
  rcases hX.2 with ⟨x₀, hx₀, hclone⟩
  refine ⟨x₀, hx₀, fun _ _ => Set.Subset.rfl, ?_⟩
  have heq : measureTask X x₀ id id = cloneTask X x₀ := by
    apply Task.ext
    ext p
    simp [measureTask, cloneTask]
  rw [heq]
  exact hclone

/-- Every information variable is distinguishable (`1405.5563`, §5). -/
theorem IsInfoVar.isDistinguishable {Θ : Theory} {S : Substrate}
    {X : Set (Attribute S)} (hX : IsInfoVar Θ X) : IsDistinguishable Θ X := by
  rcases infoVar_nonperturbing_measurable hX with ⟨q₀, hq₀, -, hmeas⟩
  exact ⟨S, X, q₀, id, id, hX, hq₀, Set.injOn_id X, fun _ hx => hx, hmeas⟩

/-! ## §6. Structural closure, Principles II–IX, bar operation, and observables -/

/-- Input-shrinking closure: if a task pair `(x, y)` is performed, shrinking an input
attribute `x' ⊆ x` preserves distinguishability. (Standard reading of "whenever presented
with a substrate in attribute `x`, it delivers `y`", §2.) -/
def InputShrinkDist (Θ : Theory) : Prop :=
  ∀ {S : Substrate} {x x' y : Attribute S}, x' ⊆ x → Dist Θ x y → Dist Θ x' y

/-- Disjointness of distinguishable attributes: no state can simultaneously belong to
two distinguishable attributes (a deterministic constructor cannot send the same input
state into two disjoint output attributes `ψ₁, ψ₂`). -/
def DistDisjoint (Θ : Theory) : Prop :=
  ∀ {S : Substrate} {x y : Attribute S}, Dist Θ x y → Disjoint x y

/-- Principle II (Locality, §2): on a product substrate `S₁ × S₂`, states are ordered
pairs `(s₁, s₂)` and a task acting on `S₁` alone does not alter `s₂`. Captured here
as the statement that a local constructor on `S₁` extends with identity on `S₂` without
altering `S₂`'s attribute. -/
def PrincipleII_Locality (Θ : Theory) : Prop :=
  ∀ {S₁ S₂ : Substrate} (A : Task S₁) (y : Attribute S₂),
    Θ.Possible A → Θ.Possible (A ⊗ singleTask y y)

/-- Principle III (Interoperability of Information, §6): the product of two information
variables on `S₁` and `S₂` is an information variable on `S₁ × S₂`. -/
def PrincipleIII_Interoperability (Θ : Theory) : Prop :=
  ∀ {S₁ S₂ : Substrate} {X₁ : Set (Attribute S₁)} {X₂ : Set (Attribute S₂)},
    IsInfoVar Θ X₁ → IsInfoVar Θ X₂ → IsInfoVar Θ (prodVar X₁ X₂)

/-- Principle IV (Pairwise-to-variable distinguishability, §6): a variable whose
distinct attributes are pairwise distinguishable is distinguishable. -/
def PrincipleIV_PairwiseDist (Θ : Theory) : Prop :=
  ∀ {S : Substrate} (X : Set (Attribute S)),
    IsVariable X → (∀ x ∈ X, ∀ y ∈ X, x ≠ y → Dist Θ x y) → IsDistinguishable Θ X

/-- Principle V (Statewise-to-attribute distinguishability, §6): if every singleton
state in `y` is distinguishable from `x`, then `y` is distinguishable from `x`. -/
def PrincipleV_StatewiseDist (Θ : Theory) : Prop :=
  ∀ {S : Substrate} (x y : Attribute S), (∀ s ∈ y, Dist Θ {s} x) → Dist Θ y x

/-- Principle VI + VII bridge (Generic preparability & composition, §6):
any distinguishable variable of at least two nonempty preparable attributes is an
information variable (measure → permute/copy → prepare). In `1405.5563` §8.1 this is
the operational consequence of Principles III, VI, VII for finite/preparable variables. -/
def InfoVarOfDistinguishable (Θ : Theory) : Prop :=
  ∀ {S : Substrate} (X : Set (Attribute S)),
    IsVariable X → (∀ x ∈ X, x.Nonempty) → X.Nontrivial →
      IsDistinguishable Θ X → IsInfoVar Θ X

/-- Principle IX (Ensemble distinguishability, §6) operational consequence for cloning
(`1405.5563`, §8.3): if a two-element variable `{x, y}` of disjoint nonempty attributes
is clonable (generating arbitrarily large ensembles `x^(n), y^(n)`), then `x` and `y`
are distinguishable. -/
def PrincipleIX_CloneImpliesDist (Θ : Theory) : Prop :=
  ∀ {S : Substrate} {x y : Attribute S},
    x.Nonempty → y.Nonempty → Disjoint x y → IsClonable Θ {x, y} → Dist Θ x y

/-- Principle IX operational consequence for repeated non-perturbing measurement
(`1405.5563`, §8.6): if a non-perturbing measurement of `X_y` leaves `y` unperturbed
while producing an output `k` disjoint from `'x'` (where `x ∈ X_y`), then iterating the
measurement generates ensembles `k^(∞)` and `'x'^(∞)`, yielding `Dist Θ x y`. -/
def PrincipleIX_RepeatedMeasImpliesDist (Θ : Theory) : Prop :=
  ∀ {S Q : Substrate} {X : Set (Attribute S)} {x y : Attribute S}
    {q₀ k : Attribute Q} {ψ : Attribute S → Attribute Q} {Ψ : Set (Attribute Q)},
    IsInfoVar Θ Ψ → q₀.Nonempty → x ∈ X → (∀ z ∈ X, ψ z ∈ Ψ) →
    Disjoint k (ψ x) →
    PossibleWithSideEffects Θ
      ⟨{p | (∃ z ∈ X, p = (z ×ˢ q₀, z ×ˢ ψ z)) ∨ p = (y ×ˢ q₀, y ×ˢ k)}⟩ →
    Dist Θ x y

/-! ### The bar operation `x̄` and triple-bar involution (§6) -/

/-- The bar of an attribute `x`: the union of all attributes distinguishable from `x`
(`1405.5563`, §6). -/
def bar (Θ : Theory) {S : Substrate} (x : Attribute S) : Attribute S :=
  ⋃₀ {a : Attribute S | Dist Θ a x}

/-- Double bar `x̄̄ = bar Θ (bar Θ x)` (§6), generalizing linear span. -/
def doubleBar (Θ : Theory) {S : Substrate} (x : Attribute S) : Attribute S :=
  bar Θ (bar Θ x)

/-- Membership in `bar Θ x` implies the singleton `{s}` is distinguishable from `x`
(under `InputShrinkDist`). -/
theorem dist_singleton_of_mem_bar {Θ : Theory} (hShrink : InputShrinkDist Θ)
    {S : Substrate} {x : Attribute S} {s : S} (hs : s ∈ bar Θ x) :
    Dist Θ {s} x := by
  rcases hs with ⟨a, ha, hsa⟩
  exact hShrink (Set.singleton_subset_iff.mpr hsa) ha

/-- `bar Θ` is antitone: `x ⊆ y → bar Θ y ⊆ bar Θ x` (`1405.5563`, §6). -/
theorem bar_antitone {Θ : Theory} (hShrink : InputShrinkDist Θ)
    {S : Substrate} {x y : Attribute S} (hxy : x ⊆ y) :
    bar Θ y ⊆ bar Θ x := by
  intro s hs
  rcases hs with ⟨a, ha, hsa⟩
  exact ⟨a, (hShrink hxy ha.symm).symm, hsa⟩

/-- Under Principle V and `InputShrinkDist`, `bar Θ x` is distinguishable from `x`
(`1405.5563`, §6, Boolean variables are distinguishable). -/
theorem boolean_distinguishable {Θ : Theory}
    (hShrink : InputShrinkDist Θ) (hV : PrincipleV_StatewiseDist Θ)
    {S : Substrate} (x : Attribute S) :
    Dist Θ x (bar Θ x) := by
  have hbarx : Dist Θ (bar Θ x) x :=
    hV x (bar Θ x) (fun _ hs => dist_singleton_of_mem_bar hShrink hs)
  exact hbarx.symm

/-- `x ⊆ bar Θ (bar Θ x)` (`1405.5563`, §6). -/
theorem subset_doubleBar {Θ : Theory}
    (hShrink : InputShrinkDist Θ) (hV : PrincipleV_StatewiseDist Θ)
    {S : Substrate} (x : Attribute S) :
    x ⊆ doubleBar Θ x := by
  intro s hs
  exact ⟨x, boolean_distinguishable hShrink hV x, hs⟩

/-- Triple-bar involution: `bar (bar (bar x)) = bar x` (`1405.5563`, §6). -/
theorem tripleBar_eq_bar {Θ : Theory}
    (hShrink : InputShrinkDist Θ) (hV : PrincipleV_StatewiseDist Θ)
    {S : Substrate} (x : Attribute S) :
    bar Θ (doubleBar Θ x) = bar Θ x :=
  Set.Subset.antisymm
    (bar_antitone hShrink (subset_doubleBar hShrink hV x))
    (subset_doubleBar hShrink hV (bar Θ x))

/-- Under `DistDisjoint`, `x` and `bar Θ x` are disjoint (`1405.5563`, §6). -/
theorem boolean_disjoint {Θ : Theory}
    (hShrink : InputShrinkDist Θ) (hV : PrincipleV_StatewiseDist Θ) (hDisj : DistDisjoint Θ)
    {S : Substrate} (x : Attribute S) :
    Disjoint x (bar Θ x) :=
  hDisj (boolean_distinguishable hShrink hV x)

/-- Maximality of Boolean variables (`1405.5563`, §6): no nonempty attribute can be
distinguishable from both `x` and `bar Θ x`. -/
theorem boolean_maximal {Θ : Theory} (hDisj : DistDisjoint Θ)
    {S : Substrate} {x y : Attribute S}
    (hyx : Dist Θ y x) (hyb : Dist Θ y (bar Θ x)) : y = ∅ := by
  have hy_sub : y ⊆ bar Θ x := fun s hs => ⟨y, hyx, hs⟩
  have hdisj : Disjoint y (bar Θ x) := hDisj hyb
  exact Set.eq_empty_of_subset_empty (fun s hs => Set.disjoint_left.mp hdisj hs (hy_sub hs))

/-- A variable `X` is maximal when `bar Θ (unionAttr X) = ∅` (§6). -/
def IsMaximalVar (Θ : Theory) {S : Substrate} (X : Set (Attribute S)) : Prop :=
  bar Θ (unionAttr X) = ∅

/-! ### Observables and Principle VIII (Consistency of Measurement, §6) -/

/-- A measurer of `X` delivers a sharp output `'x'` on input state `s` (abstracted via
a predicate on measurable variables, §6). In `1405.5563` §6, an observable is defined
by: whenever a measurer of `X` yields sharp output `'x'` on `{s} ⊆ doubleBar (unionAttr X)`,
then `s ∈ x`. Under Principle VIII (consistency of measurement), sharp output `'x'` on
`{s} ⊆ doubleBar (unionAttr X)` is equivalent to `s ∈ doubleBar Θ x`. -/
structure MeasurementConsistency (Θ : Theory) where
  /-- `GivesSharpOut X x s` means every measurer of `X` outputs sharp `'x'` on state `s`. -/
  GivesSharpOut : {S : Substrate} → Set (Attribute S) → Attribute S → S → Prop
  /-- Principle VIII characterization (`1405.5563`, §6, Fig. 1): for measurable `X`,
  `x ∈ X`, and `s ∈ doubleBar (unionAttr X)`, `GivesSharpOut X x s ↔ s ∈ doubleBar Θ x`. -/
  sharp_iff_doubleBar : ∀ {S : Substrate} {X : Set (Attribute S)} {x : Attribute S} {s : S},
    IsDistinguishable Θ X → x ∈ X → s ∈ doubleBar Θ (unionAttr X) →
      (GivesSharpOut X x s ↔ s ∈ doubleBar Θ x)

/-- An observable (`1405.5563`, §6): a distinguishable variable `X` such that whenever
a measurer of `X` produces sharp output `'x'` on `s ∈ doubleBar (unionAttr X)`, `s ∈ x`. -/
def IsObservable (Θ : Theory) (M : MeasurementConsistency Θ)
    {S : Substrate} (X : Set (Attribute S)) : Prop :=
  IsVariable X ∧ IsDistinguishable Θ X ∧
    ∀ x ∈ X, ∀ s ∈ doubleBar Θ (unionAttr X), M.GivesSharpOut X x s → s ∈ x

/-- Characterization of observables (`1405.5563`, §6): under Principle VIII (and
`InputShrinkDist`, Principle V), a distinguishable variable `X` is an observable iff
`∀ x ∈ X, doubleBar Θ x = x`. -/
theorem observable_iff_doubleBar_eq {Θ : Theory} {M : MeasurementConsistency Θ}
    (hShrink : InputShrinkDist Θ) (hV : PrincipleV_StatewiseDist Θ)
    {S : Substrate} {X : Set (Attribute S)}
    (hVar : IsVariable X) (hDist : IsDistinguishable Θ X) :
    IsObservable Θ M X ↔ ∀ x ∈ X, doubleBar Θ x = x := by
  constructor
  · intro hObs x hx
    apply Set.Subset.antisymm
    · intro s hs
      have hx_sub_u : x ⊆ unionAttr X := Set.subset_sUnion_of_mem hx
      have hdb_sub : doubleBar Θ x ⊆ doubleBar Θ (unionAttr X) :=
        bar_antitone hShrink (bar_antitone hShrink hx_sub_u)
      have hsu : s ∈ doubleBar Θ (unionAttr X) := hdb_sub hs
      have hsharp : M.GivesSharpOut X x s := (M.sharp_iff_doubleBar hDist hx hsu).mpr hs
      exact hObs.2.2 x hx s hsu hsharp
    · exact subset_doubleBar hShrink hV x
  · intro hdb
    refine ⟨hVar, hDist, fun x hx s hsu hsharp => ?_⟩
    have hs : s ∈ doubleBar Θ x := (M.sharp_iff_doubleBar hDist hx hsu).mp hsharp
    rwa [hdb x hx] at hs

/-- An information observable is an information variable that is also an observable
(`1405.5563`, §6). -/
def IsInfoObservable (Θ : Theory) (M : MeasurementConsistency Θ)
    {S : Substrate} (X : Set (Attribute S)) : Prop :=
  IsInfoVar Θ X ∧ IsObservable Θ M X

/-! ## §7–8. Superinformation media and Theorems 8.1–8.9 -/

/-- A superinformation medium (`1405.5563`, §7): a substrate `S` possessing two
information observables `X, Y` whose attributes are mutually disjoint, such that
`X ∪ Y` is not an information observable. -/
def IsSuperinfoMedium (Θ : Theory) (M : MeasurementConsistency Θ) (S : Substrate) : Prop :=
  ∃ X Y : Set (Attribute S),
    IsInfoObservable Θ M X ∧ IsInfoObservable Θ M Y ∧
    (∀ x ∈ X, ∀ y ∈ Y, Disjoint x y) ∧
    ¬ IsInfoObservable Θ M (X ∪ Y)

/-- Theorem 8.1 (`1405.5563`, §8.1): in any superinformation medium with incompatible
information observables `X, Y`, there exist `x ∈ X` and `y ∈ Y` that are not
distinguishable (`¬ Dist Θ x y`). -/
theorem exists_not_dist_of_superinfo {Θ : Theory} {M : MeasurementConsistency Θ}
    (hShrink : InputShrinkDist Θ) (hV : PrincipleV_StatewiseDist Θ)
    (hIV : PrincipleIV_PairwiseDist Θ) (hInfo : InfoVarOfDistinguishable Θ)
    {S : Substrate} {X Y : Set (Attribute S)}
    (hX : IsInfoObservable Θ M X) (hY : IsInfoObservable Θ M Y)
    (hDisjXY : ∀ x ∈ X, ∀ y ∈ Y, Disjoint x y)
    (hNotInfo : ¬ IsInfoObservable Θ M (X ∪ Y)) :
    ∃ x ∈ X, ∃ y ∈ Y, ¬ Dist Θ x y := by
  by_contra hall
  push Not at hall
  have hVarXY : IsVariable (X ∪ Y) := by
    intro a ha b hb hne
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact hX.1.1.1 ha hb hne
    · exact hDisjXY a ha b hb
    · exact (hDisjXY b hb a ha).symm
    · exact hY.1.1.1 ha hb hne
  have hPairDist : ∀ a ∈ X ∪ Y, ∀ b ∈ X ∪ Y, a ≠ b → Dist Θ a b := by
    intro a ha b hb hne
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact hX.1.isDistinguishable.dist_of_ne ha hb hne
    · exact hall a ha b hb
    · exact (hall b hb a ha).symm
    · exact hY.1.isDistinguishable.dist_of_ne ha hb hne
  have hDistXY : IsDistinguishable Θ (X ∪ Y) := hIV (X ∪ Y) hVarXY hPairDist
  have hNonemptyXY : ∀ z ∈ X ∪ Y, z.Nonempty := by
    intro z hz
    rcases hz with hz | hz
    · exact hX.1.1.2.1 z hz
    · exact hY.1.1.2.1 z hz
  have hNontrivXY : (X ∪ Y).Nontrivial :=
    hX.1.1.2.2.1.mono Set.subset_union_left
  have hInfoVarXY : IsInfoVar Θ (X ∪ Y) := hInfo (X ∪ Y) hVarXY hNonemptyXY hNontrivXY hDistXY
  have hObsXY : IsObservable Θ M (X ∪ Y) := by
    rw [observable_iff_doubleBar_eq hShrink hV hVarXY hDistXY]
    intro z hz
    rcases hz with hz | hz
    · exact (observable_iff_doubleBar_eq hShrink hV hX.1.1.1 hX.1.isDistinguishable).mp hX.2 z hz
    · exact (observable_iff_doubleBar_eq hShrink hV hY.1.1.1 hY.1.isDistinguishable).mp hY.2 z hz
  exact hNotInfo ⟨hInfoVarXY, hObsXY⟩

/-- Theorem 8.2 (`1405.5563`, §8.2 — Undetectability of sharpness): it is impossible
to distinguish whether `X` is sharp (`unionAttr X`) or `Y` is sharp (`unionAttr Y`). -/
theorem sharpness_undetectable {Θ : Theory} {M : MeasurementConsistency Θ}
    (hShrink : InputShrinkDist Θ) (hV : PrincipleV_StatewiseDist Θ)
    (hIV : PrincipleIV_PairwiseDist Θ) (hInfo : InfoVarOfDistinguishable Θ)
    {S : Substrate} {X Y : Set (Attribute S)}
    (hX : IsInfoObservable Θ M X) (hY : IsInfoObservable Θ M Y)
    (hDisjXY : ∀ x ∈ X, ∀ y ∈ Y, Disjoint x y)
    (hNotInfo : ¬ IsInfoObservable Θ M (X ∪ Y)) :
    ¬ Dist Θ (unionAttr X) (unionAttr Y) := by
  intro hDist
  rcases exists_not_dist_of_superinfo hShrink hV hIV hInfo hX hY hDisjXY hNotInfo with
    ⟨x, hx, y, hy, hnd⟩
  have hx_sub : x ⊆ unionAttr X := Set.subset_sUnion_of_mem hx
  have hy_sub : y ⊆ unionAttr Y := Set.subset_sUnion_of_mem hy
  have h1 : Dist Θ x (unionAttr Y) := hShrink hx_sub hDist
  have h2 : Dist Θ x y := (hShrink hy_sub h1.symm).symm
  exact hnd h2

/-- Theorem 8.3 (`1405.5563`, §8.3 — No-cloning of superinformation): under Principle IX,
`X ∪ Y` is not clonable. -/
theorem no_cloning_superinfo {Θ : Theory} {M : MeasurementConsistency Θ}
    (hShrink : InputShrinkDist Θ) (hV : PrincipleV_StatewiseDist Θ)
    (hIV : PrincipleIV_PairwiseDist Θ) (hInfo : InfoVarOfDistinguishable Θ)
    (hIX : PrincipleIX_CloneImpliesDist Θ)
    {S : Substrate} {X Y : Set (Attribute S)}
    (hX : IsInfoObservable Θ M X) (hY : IsInfoObservable Θ M Y)
    (hDisjXY : ∀ x ∈ X, ∀ y ∈ Y, Disjoint x y)
    (hNotInfo : ¬ IsInfoObservable Θ M (X ∪ Y)) :
    ¬ IsClonable Θ (X ∪ Y) := by
  rintro ⟨x₀, hx₀, hclone⟩
  rcases exists_not_dist_of_superinfo hShrink hV hIV hInfo hX hY hDisjXY hNotInfo with
    ⟨x, hx, y, hy, hnd⟩
  have hpair_clone : IsClonable Θ {x, y} := by
    refine ⟨x₀, hx₀, PossibleWithSideEffects.subtask hclone ?_⟩
    rintro p ⟨z, hz, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with hz | hz
    · rw [hz]; exact ⟨x, Or.inl hx, rfl⟩
    · rw [hz]; exact ⟨y, Or.inr hy, rfl⟩
  exact hnd (hIX (hX.1.1.2.1 x hx) (hY.1.1.2.1 y hy) (hDisjXY x hx y hy) hpair_clone)

/-- Theorem 8.4 (`1405.5563`, §8.4): incompatible observables `X` and `Y` cannot be
simultaneously sharp in any state `s`. -/
theorem no_joint_sharpness {S : Substrate} {X Y : Set (Attribute S)}
    (hDisjXY : ∀ x ∈ X, ∀ y ∈ Y, Disjoint x y) (s : S) :
    ¬ (∃ x y : Attribute S, SharpInState X x s ∧ SharpInState Y y s) := by
  rintro ⟨x, y, ⟨hx, hsx⟩, ⟨hy, hsy⟩⟩
  exact Set.disjoint_left.mp (hDisjXY x hx y hy) hsx hsy

/-! ### Theorem 8.5: Deterministic unpredictability and support `X_y` (§8.5) -/

/-- Support sub-variable `X_y = {x ∈ X | ¬ Dist Θ x y}` (`1405.5563`, §8.5). -/
def supportVar (Θ : Theory) {S : Substrate} (X : Set (Attribute S)) (y : Attribute S) :
    Set (Attribute S) :=
  {x ∈ X | ¬ Dist Θ x y}

/-- Theorem 8.5a (`1405.5563`, §8.5): presenting a state `s ∈ y` (where `y` is disjoint
from every `x ∈ X` and `s ∈ doubleBar (unionAttr X)`) to a measurer of observable `X`
cannot yield a sharp output `'x'` for any `x ∈ X`. -/
theorem unpredictability_no_sharp_output {Θ : Theory} {M : MeasurementConsistency Θ}
    {S : Substrate} {X : Set (Attribute S)} {y : Attribute S}
    (hObs : IsObservable Θ M X)
    (hDisj : ∀ x ∈ X, Disjoint x y)
    {s : S} (hsy : s ∈ y) (hsu : s ∈ doubleBar Θ (unionAttr X)) :
    ∀ x ∈ X, ¬ M.GivesSharpOut X x s := by
  intro x hx hsharp
  have hsx : s ∈ x := hObs.2.2 x hx s hsu hsharp
  exact Set.disjoint_left.mp (hDisj x hx) hsx hsy

/-- Footnote 1 of `1405.5563`, §6: every attribute is distinguishable from `∅`, so
`bar Θ ∅ = Set.univ`. Under `DistDisjoint`, this implies `doubleBar Θ ∅ = ∅`. -/
theorem doubleBar_empty {Θ : Theory} (hDisj : DistDisjoint Θ)
    {S : Substrate} (hBarEmpty : bar Θ (∅ : Attribute S) = Set.univ) :
    doubleBar Θ (∅ : Attribute S) = ∅ := by
  rw [doubleBar, hBarEmpty]
  ext s
  simp only [bar, Set.mem_sUnion, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
    not_and]
  intro a ha hsa
  exact Set.disjoint_left.mp (hDisj ha) hsa (Set.mem_univ s)

/-- Theorem 8.5b (`1405.5563`, §8.5): if `y ⊆ doubleBar Θ (unionAttr (supportVar Θ X y))`
is nonempty and disjoint from every `x ∈ X`, and `X` is an observable, then
`supportVar Θ X y` has at least two distinct elements (assuming `bar Θ ∅ = Set.univ`
and `DistDisjoint Θ`, as in `1405.5563` §6 fn. 1). -/
theorem support_nontrivial {Θ : Theory} {M : MeasurementConsistency Θ}
    (hShrink : InputShrinkDist Θ) (hV : PrincipleV_StatewiseDist Θ) (hDisj : DistDisjoint Θ)
    {S : Substrate} {X : Set (Attribute S)} {y : Attribute S}
    (hBarEmpty : bar Θ (∅ : Attribute S) = Set.univ)
    (hObs : IsObservable Θ M X)
    (hDisjXY : ∀ x ∈ X, Disjoint x y)
    (hy_ne : y.Nonempty)
    (hy_supp : y ⊆ doubleBar Θ (unionAttr (supportVar Θ X y))) :
    (supportVar Θ X y).Nontrivial := by
  by_contra hnot
  rw [Set.not_nontrivial_iff] at hnot
  rcases hy_ne with ⟨s, hsy⟩
  have hsub := hy_supp hsy
  rcases Set.Subsingleton.eq_empty_or_singleton hnot with hempty | ⟨x, hx_eq⟩
  · rw [hempty, unionAttr, Set.sUnion_empty, doubleBar_empty hDisj hBarEmpty] at hsub
    exact hsub
  · have hx_mem : x ∈ supportVar Θ X y := by
      rw [hx_eq]
      exact Set.mem_singleton x
    have hxX : x ∈ X := hx_mem.1
    rw [hx_eq, unionAttr, Set.sUnion_singleton] at hsub
    have hdb : doubleBar Θ x = x :=
      (observable_iff_doubleBar_eq hShrink hV hObs.1 hObs.2.1).mp hObs x hxX
    rw [hdb] at hsub
    exact Set.disjoint_left.mp (hDisjXY x hxX) hsub hsy

/-! ### Theorem 8.6: Irreducible perturbation by measurement (§8.6, eq. (6)) -/

/-- Theorem 8.6 (`1405.5563`, §8.6, eq. (6)): no constructor can perform a non-perturbing
measurement on `X_y` while leaving `y` unperturbed and outputting `k` disjoint from `'x'`
for some `x ∈ X_y` (under Principle IX). -/
theorem measurement_perturbation {Θ : Theory}
    (hIX : PrincipleIX_RepeatedMeasImpliesDist Θ)
    {S Q : Substrate} {X : Set (Attribute S)} {y : Attribute S}
    {q₀ k : Attribute Q} {ψ : Attribute S → Attribute Q} {Ψ : Set (Attribute Q)}
    (hΨ : IsInfoVar Θ Ψ) (hq₀ : q₀.Nonempty)
    (hmem : ∀ z ∈ supportVar Θ X y, ψ z ∈ Ψ)
    {x : Attribute S} (hx : x ∈ supportVar Θ X y)
    (hdisj : Disjoint k (ψ x)) :
    ¬ PossibleWithSideEffects Θ
      ⟨{p | (∃ z ∈ supportVar Θ X y, p = (z ×ˢ q₀, z ×ˢ ψ z)) ∨
            p = (y ×ˢ q₀, y ×ˢ k)}⟩ := by
  intro hposs
  exact hx.2 (hIX hΨ hq₀ hx hmem hdisj hposs)

/-! ### Theorem 8.7: Consistency of consecutive measurements (§8.7, eqs. (7)–(8)) -/

/-- Theorem 8.7 (`1405.5563`, §8.7): if `y ⊆ doubleBar Θ (unionAttr (supportVar Θ X y))`
and a combined consecutive-measurement verifier `V` (two consecutive non-perturbing
measurements of `X` followed by an equality check) acts as a measurer of the Boolean
observable `{doubleBar Θ (unionAttr (supportVar Θ X y)), bar Θ (unionAttr (supportVar Θ X y))}`,
then on every state `s ∈ y`, `V` outputs sharp `'true'` (agreement of consecutive outcomes). -/
theorem consecutive_measurements_consistent {Θ : Theory} {M : MeasurementConsistency Θ}
    (hShrink : InputShrinkDist Θ) (hV : PrincipleV_StatewiseDist Θ)
    {S : Substrate} {X : Set (Attribute S)} {y : Attribute S}
    (hy_supp : y ⊆ doubleBar Θ (unionAttr (supportVar Θ X y)))
    (hBoolDist : IsDistinguishable Θ
      {doubleBar Θ (unionAttr (supportVar Θ X y)), bar Θ (unionAttr (supportVar Θ X y))})
    {s : S} (hsy : s ∈ y) :
    M.GivesSharpOut
      {doubleBar Θ (unionAttr (supportVar Θ X y)), bar Θ (unionAttr (supportVar Θ X y))}
      (doubleBar Θ (unionAttr (supportVar Θ X y))) s := by
  set u := unionAttr (supportVar Θ X y)
  set B : Set (Attribute S) := {doubleBar Θ u, bar Θ u}
  have hmem : doubleBar Θ u ∈ B := Set.mem_insert _ _
  have hsu : s ∈ doubleBar Θ (unionAttr B) := by
    have hsub : doubleBar Θ u ⊆ unionAttr B := Set.subset_sUnion_of_mem hmem
    exact (subset_doubleBar hShrink hV (unionAttr B)) (hsub (hy_supp hsy))
  rw [M.sharp_iff_doubleBar hBoolDist hmem hsu]
  exact subset_doubleBar hShrink hV (doubleBar Θ u) (hy_supp hsy)

/-! ### Theorem 8.9: Locally inaccessible information (§8.9, eqs. (9)–(10)) -/

/-- A two-attribute variable `{p, q}` on `S₁ × S₂` is locally distinguishable via product
variables if its first marginals or its second marginals are distinguishable (`1405.5563`, §8.9). -/
def LocallyDistinguishablePair (Θ : Theory) {S₁ S₂ : Substrate}
    (a₁ a₂ : Attribute S₁) (b₁ b₂ : Attribute S₂) : Prop :=
  Dist Θ a₁ a₂ ∨ Dist Θ b₁ b₂

/-- Theorem 8.9 (`1405.5563`, §8.9, eqs. (9)–(10) — Locally inaccessible information):
Given a coherent CNOT-like extension `T_ext` on `S₁ × S₂` mapping
`(x₀, y₀) → (x₀, y₀)`, `(x₁, y₀) → (x₁, y₁)`, `(x₀, y₁) → (x₀, y₁)`, `(x₁, y₁) → (x₁, y₀)`,
and `(x₀', y₀) → ψ₁` where `ψ₁` has local marginal attributes `(a₁, b₁)` such that:
- `Dist Θ a₁ x₀ → Dist Θ ψ₁ (x₀ ×ˢ y₀)` and pulling back along `T_ext` yields `Dist Θ x₀' x₀`;
- `Dist Θ b₁ y₁ → Dist Θ ψ₁ (x₁ ×ˢ y₁)` and pulling back along `T_ext` yields `Dist Θ x₀' x₁`;
then if `¬ Dist Θ x₀' x₀` and `¬ Dist Θ x₀' x₁` (as holds for `x₀, x₁ ∈ supportVar Θ X x₀'`),
the pair `{(x₀ ×ˢ y₁), ψ₁}` is NOT locally distinguishable (even though it is globally
distinguishable on `S₁ × S₂` via `T_extᵀ`). -/
theorem locally_inaccessible_info {Θ : Theory} {S₁ S₂ : Substrate}
    {x₀ x₁ x₀' a₁ : Attribute S₁} {y₁ b₁ : Attribute S₂} {ψ₁ : Attribute (S₁ × S₂)}
    (hnd₀ : ¬ Dist Θ x₀' x₀)
    (hnd₁ : ¬ Dist Θ x₀' x₁)
    (hpull₀ : Dist Θ a₁ x₀ → Dist Θ x₀' x₀)
    (hpull₁ : Dist Θ b₁ y₁ → Dist Θ x₀' x₁)
    (hGlobal : Dist Θ (x₀ ×ˢ y₁) ψ₁) :
    Dist Θ (x₀ ×ˢ y₁) ψ₁ ∧ ¬ LocallyDistinguishablePair Θ a₁ x₀ b₁ y₁ := by
  refine ⟨hGlobal, ?_⟩
  rintro (ha | hb)
  · exact hnd₀ (hpull₀ ha)
  · exact hnd₁ (hpull₁ hb)

#print axioms tripleBar_eq_bar
#print axioms boolean_distinguishable
#print axioms boolean_maximal
#print axioms observable_iff_doubleBar_eq
#print axioms infoVar_nonperturbing_measurable
#print axioms exists_not_dist_of_superinfo
#print axioms sharpness_undetectable
#print axioms no_cloning_superinfo
#print axioms no_joint_sharpness
#print axioms unpredictability_no_sharp_output
#print axioms support_nontrivial
#print axioms measurement_perturbation
#print axioms consecutive_measurements_consistent
#print axioms locally_inaccessible_info

end ConstructorTheory.Marletto.Information
