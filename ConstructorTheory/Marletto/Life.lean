/-
Copyright (c) 2026 ben. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ben
-/
module

public import ConstructorTheory.Marletto.Information
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Constructor Theory of Life (Marletto, arXiv:1407.0681)

Formalization of Chiara Marletto, *Constructor Theory of Life*,
J. R. Soc. Interface 12 (2015), 20141226 (`arXiv:1407.0681v2`).

## Contents
- §2: Replication tasks (`replicationTask`, eq. (1)), self-reproduction tasks
  (`selfReproTask`, eq. (2)), generic resources, elementary tasks, and no-design laws
  (`NoDesignLaws`, axioms ND1–ND2).
- §2.1 & §3.1: Programmable constructors (`ProgrammableConstructor`), hierarchical
  recipe trees (`RecipeTree`), and appearance of design (`appearanceOfDesign`,
  proved non-multiplicative).
- §3.1–3.2: Main structural claims:
  - `recipeTree_possible`: hierarchical recipes over possible elementary tasks yield
    possible non-elementary tasks under `SerialCompositionPrinciple`.
  - `non_elementary_needs_non_generic`: under `NoDesignLaws`, a possible non-elementary
    task cannot be performed directly by generic resources alone (Claim 3.1).
  - `replicator_vehicle_self_reproduction`: replicator–vehicle architecture (copy phase
    eq. (3) + construction phase) achieves self-reproduction with heredity (Claim 3.2).
- §4.2: Quantum-mechanical kinematical model (eq. (4)):
  - `quantum_rv_orthogonality_forced`: unitarity of eq. (4) + orthogonality of distinct
    vehicle subspaces forces orthogonality of distinct replicator subspaces.
  - `quantum_rv_dimension_bound`: subspace dimension feasibility inequality.
  - Explicit qubit CNOT-copy + controlled-build unitary bijection model (`qubitCopy`,
    `qubitBuild`, `qubitRV_involution`, `qubitRV_reproduces_with_heredity`), fixing the
    shadowed summation index in eq. (4) / `U_s` on p. 25 of `1407.0681v2`.
-/

@[expose] public section

namespace ConstructorTheory.Marletto.Life

open ConstructorTheory
open ConstructorTheory.Task
open ConstructorTheory.Theory
open ConstructorTheory.Marletto.Information
open scoped InnerProductSpace

/-! ## §2. Replication, self-reproduction, and no-design laws -/

/-- Replication task (`1407.0681`, §2, eq. (1)): `⋃_{x ∈ Σ} {(x, N) → (x, x)}` on
`S × S` (with waste absorbed into `PossibleWithSideEffects`). -/
def replicationTask {S : Substrate} (X : Set (Attribute S)) (N : Attribute S) :
    Task (S × S) :=
  cloneTask X N

/-- Self-reproduction task (`1407.0681`, §2, eq. (2)): transforming raw materials `N`
into another instance of self-reproducer attribute `selfAttr`. -/
def selfReproTask {S : Substrate} (N selfAttr : Attribute S) : Task S :=
  singleTask N selfAttr

/-- No-design laws (`1407.0681`, §2, p. 8, conditions ND1–ND2):
- `Elementary T`: `T` is one of the simple physically elementary tasks.
- `GenericConstructor C`: `C` is a constructor built solely from generic resources.
- `nd1_nd2`: generic resources acting alone can only perform elementary tasks (never
  a good approximation to a constructor for any non-elementary task). -/
structure NoDesignLaws (Θ : Theory) where
  Elementary : {S : Substrate} → Task S → Prop
  GenericConstructor : {S : Substrate} → Θ.Constructor S → Prop
  /-- Axioms ND1–ND2 (`1407.0681`, §2, p. 8): no generic-resource constructor performs
  a non-elementary task. -/
  generic_only_elementary : ∀ {S : Substrate} (C : Θ.Constructor S) (T : Task S),
    GenericConstructor C → Θ.Performs C T → Elementary T

/-- Claim 3.1a (`1407.0681`, §3.1): Under `NoDesignLaws`, any constructor that performs
a non-elementary task must be non-generic (cannot arise directly from generic resources
acting only on generic resources). -/
theorem non_elementary_needs_non_generic {Θ : Theory} (ND : NoDesignLaws Θ)
    {S : Substrate} {T : Task S} (hNonElem : ¬ ND.Elementary T)
    (hPoss : Θ.Possible T) :
    ∃ C : Θ.Constructor S, Θ.Performs C T ∧ ¬ ND.GenericConstructor C := by
  rcases hPoss with ⟨C, hC⟩
  refine ⟨C, hC, fun hGen => hNonElem (ND.generic_only_elementary C T hGen hC)⟩

/-! ## §2.1 & §3.1. Programmable constructors, recipes, and appearance of design -/

/-- A programmable constructor (`1407.0681`, §2.1, p. 11): a vehicle taking a recipe `p`
from an information variable `recipes` on medium `M`, whose repertoire maps each `p` to
a task `repertoire p` on target substrate `S` that becomes possible when programmed with `p`. -/
structure ProgrammableConstructor (Θ : Theory) (M S : Substrate) where
  recipes : Set (Attribute M)
  recipes_info : IsInfoVar Θ recipes
  repertoire : Attribute M → Task S
  executes : ∀ p ∈ recipes, Θ.Possible (repertoire p)

/-- A hierarchical recipe tree decomposing a task on `S` into serial compositions of
leaf tasks (`1407.0681`, §3.1, pp. 12–13). -/
inductive RecipeTree (S : Substrate) where
  | leaf (T : Task S) : RecipeTree S
  | seq (R₁ R₂ : RecipeTree S) : RecipeTree S

/-- The net task specified by a `RecipeTree`. -/
def RecipeTree.eval {S : Substrate} : RecipeTree S → Task S
  | .leaf T => T
  | .seq R₁ R₂ => R₁.eval ⊚ R₂.eval

/-- All leaf tasks of a recipe tree satisfy predicate `P`. -/
def RecipeTree.AllLeaves {S : Substrate} (P : Task S → Prop) : RecipeTree S → Prop
  | .leaf T => P T
  | .seq R₁ R₂ => R₁.AllLeaves P ∧ R₂.AllLeaves P

/-- §3.1 (`1407.0681`): Under `SerialCompositionPrinciple`, any hierarchical recipe
bottoming out in possible elementary tasks specifies a possible task. -/
theorem recipeTree_possible {Θ : Theory} (hSerial : Θ.SerialCompositionPrinciple)
    {S : Substrate} (R : RecipeTree S)
    (hLeaves : R.AllLeaves (fun T => Θ.Possible T)) :
    Θ.Possible R.eval := by
  induction R with
  | leaf T => exact hLeaves
  | seq R₁ R₂ ih₁ ih₂ => exact hSerial R₁.eval R₂.eval (ih₁ hLeaves.1) (ih₂ hLeaves.2)

/-- §3.1.1 (`1407.0681`, pp. 14–15): Appearance of design is measured by the number
(count) of fine-tuned sub-recipes in a recipe tree, rather than a multiplicative
probability. -/
def appearanceOfDesign {S : Substrate} (isFineTuned : Task S → Bool) : RecipeTree S → ℕ
  | .leaf T => if isFineTuned T then 1 else 0
  | .seq R₁ R₂ => appearanceOfDesign isFineTuned R₁ + appearanceOfDesign isFineTuned R₂

/-- §3.1.1 (`1407.0681`, p. 15): Appearance of design is additive across sequential
sub-recipes (contrasting with multiplicative probabilities). -/
theorem appearanceOfDesign_additive {S : Substrate} (isFineTuned : Task S → Bool)
    (R₁ R₂ : RecipeTree S) :
    appearanceOfDesign isFineTuned (.seq R₁ R₂) =
      appearanceOfDesign isFineTuned R₁ + appearanceOfDesign isFineTuned R₂ :=
  rfl

/-! ## §3.2. Replicator–vehicle logic (Eq. (3)) -/

/-- Replicator–vehicle architecture (`1407.0681`, §3.2, eq. (3), Fig. 2):
- Replicator substrate `RSub` with digital/discrete information variable `Σ` (recipes).
- Vehicle substrate `VSub` with vehicle attributes `V : Attribute RSub → Attribute VSub`.
- Generic raw materials `N_R` (for replicator copy) and `N_V` (for vehicle construction).
- **Copy phase** (heredity): universal copier `C` replicates any `r ∈ Σ` onto `N_R` while
  leaving the parent vehicle `V s` and blank `N_V` untouched.
- **Construction phase**: builder `B` reads `r` and builds `V r` from `N_V` while leaving
  `(r, V s)` and the copied `r` untouched. -/
structure ReplicatorVehicle (Θ : Theory) (RSub VSub : Substrate) where
  recipes : Set (Attribute RSub)
  recipes_info : IsInfoVar Θ recipes
  vehicle : Attribute RSub → Attribute VSub
  rawR : Attribute RSub
  rawV : Attribute VSub
  /-- Copy phase (eq. (3)): `((r, V s), (N_R, N_V)) → ((r, V s), (r, N_V))` for all
  `r, s ∈ recipes` (universal copier = heredity). -/
  copyPhase_possible :
    Θ.Possible
      ⟨{p | ∃ r ∈ recipes, ∃ s ∈ recipes,
        p = ((r ×ˢ vehicle s) ×ˢ (rawR ×ˢ rawV), (r ×ˢ vehicle s) ×ˢ (r ×ˢ rawV))}⟩
  /-- Construction phase: `((r, V s), (r, N_V)) → ((r, V s), (r, V r))` for all
  `r, s ∈ recipes`. -/
  buildPhase_possible :
    Θ.Possible
      ⟨{p | ∃ r ∈ recipes, ∃ s ∈ recipes,
        p = ((r ×ˢ vehicle s) ×ˢ (r ×ˢ rawV), (r ×ˢ vehicle s) ×ˢ (r ×ˢ vehicle r))}⟩

/-- Claim 3.2 sufficiency (`1407.0681`, §3.2, eq. (3)): Under `SerialCompositionPrinciple`,
the replicator–vehicle architecture performs full self-reproduction with heredity:
`((r, V s), (N_R, N_V)) → ((r, V s), (r, V r))` for all `r, s ∈ recipes` (in particular,
self-reproduction when `r = s` and hereditary variation when `r ≠ s`). -/
theorem replicator_vehicle_self_reproduction {Θ : Theory}
    (hSerial : Θ.SerialCompositionPrinciple)
    {RSub VSub : Substrate} (RV : ReplicatorVehicle Θ RSub VSub) :
    Θ.Possible
      ⟨{p | ∃ r ∈ RV.recipes, ∃ s ∈ RV.recipes,
        p = ((r ×ˢ RV.vehicle s) ×ˢ (RV.rawR ×ˢ RV.rawV),
             (r ×ˢ RV.vehicle s) ×ˢ (r ×ˢ RV.vehicle r))}⟩ := by
  have hcomp := hSerial _ _ RV.copyPhase_possible RV.buildPhase_possible
  refine Possible.subtask hcomp ?_
  rintro p ⟨r, hr, s, hs, rfl⟩
  rw [mem_serial_pairs]
  exact ⟨(r ×ˢ RV.vehicle s) ×ˢ (r ×ˢ RV.rawV), ⟨r, hr, s, hs, rfl⟩, ⟨r, hr, s, hs, rfl⟩⟩

/-! ## §4.2. Quantum-mechanical kinematical model (Eq. (4)) -/

/-- §4.2 (`1407.0681`, p. 24): Orthogonality of distinct vehicle subspaces together with
unitarity (inner-product preservation) of the replication-and-construction map (eq. (4))
forces distinct replicator subspaces to be mutually orthogonal.

Abstracted over an inner-product space `H_tot` carrying the tensor product
`H_r ⊗ H_v ⊗ H_env` via a product embedding `embed : H_r → H_v → H_tot` satisfying
`⟪embed r₁ v, embed r₂ v⟫ = ⟪r₁, r₂⟫ * ‖v‖²`. -/
theorem quantum_rv_orthogonality_forced
    {H_r H_v H_tot : Type}
    [NormedAddCommGroup H_r] [InnerProductSpace ℂ H_r]
    [NormedAddCommGroup H_v] [InnerProductSpace ℂ H_v]
    [NormedAddCommGroup H_tot] [InnerProductSpace ℂ H_tot]
    {ι : Type}
    (R : ι → Submodule ℂ H_r)
    (outSub : ι → Submodule ℂ H_tot)
    (embed : H_r → H_v → H_tot)
    (hembed : ∀ (r₁ r₂ : H_r) (v : H_v),
      ⟪embed r₁ v, embed r₂ v⟫_ℂ = ⟪r₁, r₂⟫_ℂ * (‖v‖ ^ 2 : ℂ))
    (U : H_tot → H_tot)
    (hU_unitary : ∀ x y : H_tot, ⟪U x, U y⟫_ℂ = ⟪x, y⟫_ℂ)
    (v₀ : H_v) (hv₀ : v₀ ≠ 0)
    (hMap : ∀ (s : ι) (r : H_r), r ∈ R s → U (embed r v₀) ∈ outSub s)
    (hOutOrth : ∀ {s s' : ι}, s ≠ s' →
      ∀ x ∈ outSub s, ∀ y ∈ outSub s', ⟪x, y⟫_ℂ = 0)
    {s s' : ι} (hne : s ≠ s') {r₁ r₂ : H_r} (hr₁ : r₁ ∈ R s) (hr₂ : r₂ ∈ R s') :
    ⟪r₁, r₂⟫_ℂ = 0 := by
  have h0 : ⟪U (embed r₁ v₀), U (embed r₂ v₀)⟫_ℂ = 0 :=
    hOutOrth hne _ (hMap s r₁ hr₁) _ (hMap s' r₂ hr₂)
  rw [hU_unitary, hembed] at h0
  have hnorm_ne : ((‖v₀‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < ‖v₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv₀)
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
  have hnorm_ne' : (‖v₀‖ : ℂ) ^ 2 ≠ 0 := by
    simpa [Complex.ofReal_pow] using hnorm_ne
  exact (mul_eq_zero.mp h0).resolve_right hnorm_ne'

/-- §4.2 (`1407.0681`, p. 24): Rank/dimension feasibility inequality for eq. (4):
when `h_N_r ≤ h_R_s'`, `h_N_v ≤ h_V_s'`, and `h_N_r ≤ d_r`, `h_N_v ≤ d_v`, the output
subspace dimension `h_R_s'² * h_V_s * h_V_s' * (d_r * d_v)^w` is at least the input
subspace dimension `h_R_s' * h_V_s * (h_N_r * h_N_v)^(w + 1)`. -/
theorem quantum_rv_dimension_bound
    {hR hVs hVs' hNr hNv dr dv w : ℕ}
    (h1 : hNr ≤ hR) (h2 : hNv ≤ hVs') (h3 : hNr ≤ dr) (h4 : hNv ≤ dv) :
    hR * hVs * (hNr * hNv) ^ (w + 1) ≤ hR ^ 2 * hVs * hVs' * (dr * dv) ^ w := by
  have hpow : (hNr * hNv) ^ w ≤ (dr * dv) ^ w :=
    Nat.pow_le_pow_left (Nat.mul_le_mul h3 h4) w
  have hbase : hNr * hNv ≤ hR * hVs' := Nat.mul_le_mul h1 h2
  calc
    hR * hVs * (hNr * hNv) ^ (w + 1)
        = (hR * hVs) * (hNr * hNv) * (hNr * hNv) ^ w := by
          rw [pow_succ]; ring
    _ ≤ (hR * hVs) * (hR * hVs') * (dr * dv) ^ w := by
          exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hbase) hpow
    _ = hR ^ 2 * hVs * hVs' * (dr * dv) ^ w := by ring

/-! ### Explicit qubit kinematical model (§4.2, p. 25, fixing `U_s` index shadowing) -/

/-- Bitwise XOR on `Fin n → Bool` (implements qubit-by-qubit CNOT on computational basis). -/
def bitXor {n : ℕ} (a b : Fin n → Bool) : Fin n → Bool :=
  fun i => xor (a i) (b i)

@[simp]
theorem bitXor_self_cancel {n : ℕ} (a b : Fin n → Bool) :
    bitXor a (bitXor a b) = b := by
  funext i
  simp [bitXor]

@[simp]
theorem bitXor_false {n : ℕ} (a : Fin n → Bool) :
    bitXor a (fun _ => false) = a := by
  funext i
  simp [bitXor]

/-- §4.2 (`1407.0681`, p. 25): Qubit copy unitary `C` on
`(parent_r, parent_v, child_r, child_v)` acting via bitwise CNOT from `parent_r` to
`child_r` (conditioned on `parent_v` being a valid vehicle, here universal over `v`). -/
def qubitCopy {r v : ℕ}
    (state : (Fin r → Bool) × (Fin v → Bool) × (Fin r → Bool) × (Fin v → Bool)) :
    (Fin r → Bool) × (Fin v → Bool) × (Fin r → Bool) × (Fin v → Bool) :=
  (state.1, state.2.1, bitXor state.1 state.2.2.1, state.2.2.2)

/-- §4.2 (`1407.0681`, p. 25): Qubit construction unitary `B` (fixing the shadowed index
in `U_s` so *any* parent vehicle `parent_v` executes recipe `parent_r` to build
`build parent_r` on `child_v` via bitwise XOR). -/
def qubitBuild {r v : ℕ} (build : (Fin r → Bool) → (Fin v → Bool))
    (state : (Fin r → Bool) × (Fin v → Bool) × (Fin r → Bool) × (Fin v → Bool)) :
    (Fin r → Bool) × (Fin v → Bool) × (Fin r → Bool) × (Fin v → Bool) :=
  (state.1, state.2.1, state.2.2.1, bitXor (build state.1) state.2.2.2)

/-- Both `qubitCopy` and `qubitBuild` are involutions, hence bijective (defining
permutation unitary operators on the computational basis of `2^(2r+2v)` states). -/
theorem qubitCopy_involutive {r v : ℕ} : Function.Involutive (@qubitCopy r v) := by
  intro ⟨pr, pv, cr, cv⟩
  simp [qubitCopy]

theorem qubitBuild_involutive {r v : ℕ} (build : (Fin r → Bool) → (Fin v → Bool)) :
    Function.Involutive (qubitBuild build) := by
  intro ⟨pr, pv, cr, cv⟩
  simp [qubitBuild]

/-- §4.2, eq. (4): The composite unitary `U = B ∘ C` is bijective and performs exact
self-reproduction (when `pv = build pr`) and heredity (for arbitrary `pr, pv`) from
blank raw material `(0^r, 0^v)`. -/
theorem qubitRV_reproduces_with_heredity {r v : ℕ}
    (build : (Fin r → Bool) → (Fin v → Bool)) :
    Function.Bijective (qubitBuild build ∘ qubitCopy) ∧
    ∀ (pr : Fin r → Bool) (pv : Fin v → Bool),
      (qubitBuild build ∘ qubitCopy) (pr, pv, fun _ => false, fun _ => false) =
        (pr, pv, pr, build pr) := by
  refine ⟨(qubitBuild_involutive build).bijective.comp qubitCopy_involutive.bijective, ?_⟩
  intro pr pv
  simp [qubitCopy, qubitBuild]

#print axioms non_elementary_needs_non_generic
#print axioms recipeTree_possible
#print axioms appearanceOfDesign_additive
#print axioms replicator_vehicle_self_reproduction
#print axioms quantum_rv_orthogonality_forced
#print axioms quantum_rv_dimension_bound
#print axioms qubitRV_reproduces_with_heredity

end ConstructorTheory.Marletto.Life
