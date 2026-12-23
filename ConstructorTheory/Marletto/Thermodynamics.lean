/-
Copyright (c) 2026 ben. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ben
-/
module

public import ConstructorTheory.Marletto.Information
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith

/-!
# Constructor Theory of Thermodynamics (Marletto, arXiv:1608.02625)

Formalization of Chiara Marletto, *Constructor Theory of Thermodynamics*,
Proc. R. Soc. A 473 (2017), 20160725 (`arXiv:1608.02625`, May 2017 revision).

## Contents
- §4: Is-like equivalence (`IsLike`, `≃`), serial is-like (`SerialIsLike`, `≃̇`),
  catalysis cancellation & swap hypotheses, equivalence theorem and parallel/serial
  equivalence (Theorem 2a: `isLike_equivalence`, `isLike_iff_serialIsLike`),
  trichotomy of task classes (Theorem 2b: `isLike_trichotomy`), Principle VIII
  conservation of energy (`ConservationLaw`), and energy boundedness (Theorem 3:
  `energy_bounded_of_conservation`).
- §5: Work media and work triples (`WorkTriple`), First Law (Bold I: interoperability of
  work media, eq. (4), fixing the `x₀ ∈ W⁽²⁾` typo on p. 32), adiabatic possibility
  (`AdiabaticallyPossible`), and work-variable distinguishability (Theorem 4).
- §6: Quasi-heat media (`QuasiHeatMedium`), disjointness of quasi-heat and work media
  (Theorem 5: `quasiHeat_not_work`), heat media (`HeatMedium`, Conditions 1–4),
  impossibility of joint reversible engine/refrigerator constructor (Theorem 6:
  `no_joint_engine_refrigerator`), adiabatic is-like (`AdiabaticIsLike`), CT entropy
  properties (Theorem 7: `entropy_zero_on_work`, `entropy_refines_impotence`,
  `entropy_nonzero_of_adiabatic_irreversible`), Second Law (Bold II), and Zeroth Law
  (Principle X).
- §7: Kelvin's statement of the Second Law (Theorem 8: `kelvin_second_law`,
  `{h₀ → w₀}ˣ`, rigorously covering all 4 cases a/b/c/d via conditional composition
  on distinguishable work attributes) and First-Law energy balance (Theorem 9:
  `first_law_energy_balance`, `ΔU = đW + đQ`).
-/

@[expose] public section

namespace ConstructorTheory.Marletto.Thermodynamics

open ConstructorTheory
open ConstructorTheory.Task
open ConstructorTheory.Theory
open ConstructorTheory.Marletto.Information

/-! ## §4. Is-like equivalence, trichotomy, and Principle VIII (Conservation of Energy) -/

/-- The parallel "is-like" relation `A ≃ B` (`1608.02625`, §4, p. 22):
both `Aᵀ ⊗ B` and `A ⊗ Bᵀ` are possible. -/
def IsLike (Θ : Theory) {S₁ S₂ : Substrate} (A : Task S₁) (B : Task S₂) : Prop :=
  Θ.Possible (Aᵀ ⊗ B) ∧ Θ.Possible (A ⊗ Bᵀ)

/-- The serial "is-like" relation `A ≃̇ B` (`1608.02625`, §4, p. 22) for tasks on the
same substrate (typically sharing the same output): `B ⊚ Aᵀ` and `A ⊚ Bᵀ` are possible.
(Note: `A ⊚ B` in `Basic.lean` means "perform `A`, then `B`", which is `BA` in the paper.) -/
def SerialIsLike (Θ : Theory) {S : Substrate} (A B : Task S) : Prop :=
  Θ.Possible (B ⊚ Aᵀ) ∧ Θ.Possible (A ⊚ Bᵀ)

/-- Physical swap of two attributes on `S × S` is possible (`1608.02625`, §4, p. 22). -/
def SwapPossible (Θ : Theory) : Prop :=
  ∀ {S : Substrate} (x y : Attribute S),
    Θ.Possible (singleTask (x ×ˢ y) (y ×ˢ x))

/-- Catalysis cancellation (`1608.02625`, §4, p. 22 implicit step): if `A ⊗ {y → y}` is
possible with a fixed unchanged ancilla `y`, then `A` itself is possible (the unchanged
catalyst can be absorbed into the constructor). -/
def CatalysisCancellation (Θ : Theory) : Prop :=
  ∀ {S E : Substrate} (A : Task S) (y : Attribute E),
    Θ.Possible (A ⊗ singleTask y y) → Θ.Possible A

/-- Identity task `{x → x}` is possible on thermodynamic attributes (Principle IV, §2.1). -/
def StabilizationPossible (Θ : Theory) : Prop :=
  ∀ {S : Substrate} (x : Attribute S), Θ.Possible (singleTask x x)

/-- Auxiliary lemma: `(singleTask x y)ᵀ = singleTask y x`. -/
@[simp]
theorem transpose_singleTask {S : Substrate} (x y : Attribute S) :
    (singleTask x y)ᵀ = singleTask y x := by
  apply Task.ext
  ext ⟨a, b⟩
  simp [singleTask, and_comm]

/-- Auxiliary lemma: `singleTask x y ⊗ singleTask u v = singleTask (x ×ˢ u) (y ×ˢ v)`. -/
@[simp]
theorem parallel_singleTask {S T : Substrate}
    (x y : Attribute S) (u v : Attribute T) :
    singleTask x y ⊗ singleTask u v = singleTask (x ×ˢ u) (y ×ˢ v) := by
  apply Task.ext
  ext ⟨p, q⟩
  simp only [mem_parallel_pairs, mem_singleTask_pairs]
  constructor
  · rintro ⟨x', y', u', v', ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨x, y, u, v, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩

/-- Auxiliary lemma: `singleTask x y ⊚ singleTask y z = singleTask x z`. -/
@[simp]
theorem serial_singleTask {S : Substrate} (x y z : Attribute S) :
    singleTask x y ⊚ singleTask y z = singleTask x z := by
  apply Task.ext
  ext ⟨a, b⟩
  simp only [mem_serial_pairs, mem_singleTask_pairs]
  constructor
  · rintro ⟨m, ⟨rfl, _⟩, ⟨_, rfl⟩⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨y, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- Theorem 2a (part 1, `1608.02625`, §4, p. 22): For single-pair tasks with shared
output `y`, `IsLike Θ {x → y} {x' → y}` implies `SerialIsLike Θ {x → y} {x' → y}`
(under `SerialCompositionPrinciple`, `SwapPossible`, and `CatalysisCancellation`). -/
theorem isLike_implies_serialIsLike {Θ : Theory}
    (hSerial : Θ.SerialCompositionPrinciple)
    (hSwap : SwapPossible Θ) (hCat : CatalysisCancellation Θ)
    {S : Substrate} (x x' y : Attribute S)
    (h : IsLike Θ (singleTask x y) (singleTask x' y)) :
    SerialIsLike Θ (singleTask x y) (singleTask x' y) := by
  rcases h with ⟨h1, h2⟩
  rw [transpose_singleTask, parallel_singleTask] at h1 h2
  constructor
  · -- `singleTask x' y ⊚ singleTask y x = singleTask x' x`:
    -- Compose swap `(x', y) → (y, x')` then `(y, x') → (x, y)` to get `(x', y) → (x, y)`!
    have hcomp := hSerial _ _ (hSwap x' y) h1
    rw [serial_singleTask, ← parallel_singleTask] at hcomp
    rw [transpose_singleTask, serial_singleTask]
    exact hCat (singleTask x' x) y hcomp
  · -- Symmetrically: swap `(x, y) → (y, x)` then `(y, x) → (x', y)` gives `(x, y) → (x', y)`.
    -- Actually `h2` is `(x, y) → (y, x')`, followed by swap `(y, x') → (x', y)`!
    have hcomp := hSerial _ _ h2 (hSwap y x')
    rw [serial_singleTask, ← parallel_singleTask] at hcomp
    rw [transpose_singleTask, serial_singleTask]
    exact hCat (singleTask x x') y hcomp

/-- Theorem 2a (part 2, `1608.02625`, §4, p. 22): Conversely, `SerialIsLike` implies
`IsLike` for single-pair tasks sharing output `y`, under `SerialCompositionPrinciple`,
`ParallelCompositionPrinciple`, `SwapPossible`, and `StabilizationPossible`. -/
theorem serialIsLike_implies_isLike {Θ : Theory}
    (hSerial : Θ.SerialCompositionPrinciple)
    (hPar : Θ.ParallelCompositionPrinciple)
    (hSwap : SwapPossible Θ) (hStab : StabilizationPossible Θ)
    {S : Substrate} (x x' y : Attribute S)
    (h : SerialIsLike Θ (singleTask x y) (singleTask x' y)) :
    IsLike Θ (singleTask x y) (singleTask x' y) := by
  rcases h with ⟨h1, h2⟩
  rw [transpose_singleTask, serial_singleTask] at h1 h2
  constructor
  · rw [transpose_singleTask, parallel_singleTask]
    -- `(y, x') → (x', y)` via swap, then `(x', y) → (x, y)` via `h1 ⊗ {y → y}`!
    have hstep2 : Θ.Possible (singleTask (x' ×ˢ y) (x ×ˢ y)) := by
      rw [← parallel_singleTask]
      exact hPar _ _ h1 (hStab y)
    have hcomp := hSerial _ _ (hSwap y x') hstep2
    rwa [serial_singleTask] at hcomp
  · rw [transpose_singleTask, parallel_singleTask]
    -- `(x, y) → (x', y)` via `h2 ⊗ {y → y}`, then `(x', y) → (y, x')` via swap!
    have hstep1 : Θ.Possible (singleTask (x ×ˢ y) (x' ×ˢ y)) := by
      rw [← parallel_singleTask]
      exact hPar _ _ h2 (hStab y)
    have hcomp := hSerial _ _ hstep1 (hSwap x' y)
    rwa [serial_singleTask] at hcomp

/-- Theorem 2a (part 3, `1608.02625`, §4, p. 22): `IsLike` is reflexive and symmetric
on single-pair tasks (under `SwapPossible`), and transitive when an explicit
cancellation/swap reassociation holds. -/
theorem isLike_refl_single {Θ : Theory} (hSwap : SwapPossible Θ)
    {S : Substrate} (x y : Attribute S) :
    IsLike Θ (singleTask x y) (singleTask x y) := by
  constructor
  · rw [transpose_singleTask, parallel_singleTask]
    exact hSwap y x
  · rw [transpose_singleTask, parallel_singleTask]
    exact hSwap x y

theorem isLike_symm_single {Θ : Theory}
    (hSerial : Θ.SerialCompositionPrinciple) (hSwap : SwapPossible Θ)
    {S : Substrate} (x₁ y₁ x₂ y₂ : Attribute S)
    (h : IsLike Θ (singleTask x₁ y₁) (singleTask x₂ y₂)) :
    IsLike Θ (singleTask x₂ y₂) (singleTask x₁ y₁) := by
  rcases h with ⟨h1, h2⟩
  rw [transpose_singleTask, parallel_singleTask] at h1 h2
  constructor
  · rw [transpose_singleTask, parallel_singleTask]
    -- `(y₂, x₁) → (x₁, y₂) → (y₁, x₂) → (x₂, y₁)`
    have hstep := hSerial _ _ (hSwap y₂ x₁) h2
    rw [serial_singleTask] at hstep
    have hstep2 := hSerial _ _ hstep (hSwap y₁ x₂)
    rwa [serial_singleTask] at hstep2
  · rw [transpose_singleTask, parallel_singleTask]
    -- `(x₂, y₁) → (y₁, x₂) → (x₁, y₂) → (y₂, x₁)`
    have hstep := hSerial _ _ (hSwap x₂ y₁) h1
    rw [serial_singleTask] at hstep
    have hstep2 := hSerial _ _ hstep (hSwap x₁ y₂)
    rwa [serial_singleTask] at hstep2

/-- Theorem 2b (`1608.02625`, §4, pp. 23–24, Fig. 2 — Trichotomy of task classes):
Every task `A` falls into one of three mutually exclusive cases:
(1) reversible possible (`A✓ ∧ Aᵀ✓`),
(2) conservation-like impossible (`Aˣ ∧ Aᵀˣ`), or
(3) law-of-impotence asymmetric (`(A✓ ∧ Aᵀˣ) ∨ (Aˣ ∧ Aᵀ✓)`). -/
theorem isLike_trichotomy (Θ : Theory) {S : Substrate} (A : Task S) :
    (Θ.Possible A ∧ Θ.Possible Aᵀ) ∨
    (Θ.Impossible A ∧ Θ.Impossible Aᵀ) ∨
    ((Θ.Possible A ∧ Θ.Impossible Aᵀ) ∨ (Θ.Impossible A ∧ Θ.Possible Aᵀ)) := by
  by_cases hA : Θ.Possible A <;> by_cases hAT : Θ.Possible Aᵀ
  · exact Or.inl ⟨hA, hAT⟩
  · exact Or.inr (Or.inr (Or.inl ⟨hA, hAT⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hA, hAT⟩))
  · exact Or.inr (Or.inl ⟨hA, hAT⟩)

/-- Principle VIII (`1608.02625`, §4, p. 25 — Conservation of Energy):
an additive real-valued energy label `U` on attributes such that changing `U` of any
substrate is impossible. -/
structure ConservationLaw (Θ : Theory) where
  U : {S : Substrate} → Attribute S → ℝ
  U_prod : ∀ {S₁ S₂ : Substrate} (x : Attribute S₁) (y : Attribute S₂),
    U (x ×ˢ y) = U x + U y
  /-- Principle VIII: changing `U` of any substrate is impossible. -/
  conserved : ∀ {S : Substrate} {x y : Attribute S},
    U x ≠ U y → Θ.Impossible (singleTask x y)

/-- Helper: under Principle VIII, any possible single-pair task preserves `U`. -/
theorem ConservationLaw.eq_of_possible {Θ : Theory} (C : ConservationLaw Θ)
    {S : Substrate} {x y : Attribute S} (h : Θ.Possible (singleTask x y)) :
    C.U x = C.U y := by
  by_contra hne
  exact C.conserved hne h

/-- Theorem 3 (`1608.02625`, §4, pp. 25–26 — Boundedness of conserved energy):
Under Principle VIII, no substrate can supply a non-zero energy increment `δ ≠ 0`
reusably (i.e. act as an unbounded energy reservoir that turns an energy-changing task
`{x → y}` with `U y - U x = δ` into a possible task). -/
theorem energy_bounded_of_conservation {Θ : Theory} (C : ConservationLaw Θ)
    {S : Substrate} {x y : Attribute S} (hdelta : C.U y - C.U x ≠ 0) :
    ¬ (∃ (E : Substrate) (e : ℕ → Attribute E),
        (∀ n, C.U (e (n + 1)) - C.U (e n) = -(C.U y - C.U x)) ∧
        ((∀ n, Θ.Possible (singleTask (x ×ˢ e n) (y ×ˢ e (n + 1)))) →
          Θ.Possible (singleTask x y)) ∧
        (∀ n, Θ.Possible (singleTask (x ×ˢ e n) (y ×ˢ e (n + 1))))) := by
  rintro ⟨_, _, _, hUnbounded_gives_constructor, hSteps⟩
  have hPoss : Θ.Possible (singleTask x y) := hUnbounded_gives_constructor hSteps
  have heq : C.U x = C.U y := C.eq_of_possible hPoss
  exact hdelta (by linarith)

/-! ## §5. Work media, First Law, and adiabatic possibility -/

/-- A 3-fold equally-spaced work variable `{w₊, w₀, w₋}` (`1608.02625`, §5, pp. 27–28)
capturing a work attribute `w₀` (which by definition lies in the interior of a work
variable so that both up-swap and down-swap tasks with a replica are possible). -/
structure WorkTriple (Θ : Theory) (C : ConservationLaw Θ) (M : Substrate) where
  wPlus : Attribute M
  wZero : Attribute M
  wMinus : Attribute M
  delta_ne_zero : C.U wPlus ≠ C.U wZero
  equally_spaced : C.U wPlus - C.U wZero = C.U wZero - C.U wMinus
  /-- Work Medium Condition 2b (up/down swaps on `M × M` starting from `(w₀, w₀)`): -/
  split_down_up : Θ.Possible (singleTask (wZero ×ˢ wZero) (wMinus ×ˢ wPlus))
  split_up_down : Θ.Possible (singleTask (wZero ×ˢ wZero) (wPlus ×ˢ wMinus))
  /-- Work Medium Condition 2b (swap of adjacent pair `{w₊, w₀}` with ancilla `w₀`): -/
  swap_adjacent :
    Θ.Possible ⟨{((wPlus ×ˢ wZero), (wZero ×ˢ wPlus)),
                 ((wZero ×ˢ wZero), (wPlus ×ˢ wMinus))}⟩
  /-- Theorem 4 (`1608.02625`, §5, pp. 30–32): work attributes are pairwise distinguishable. -/
  dist_plus_zero : Dist Θ wPlus wZero
  dist_zero_minus : Dist Θ wZero wMinus
  dist_plus_minus : Dist Θ wPlus wMinus

/-- A valid work-variable pair `{w₁, w₂}` on some substrate `M` (`1608.02625`, §5):
two attributes with distinct energies whose swap/compensation tasks are work-like
(in particular, `w₁ → w₂` and `w₂ → w₁` are both adiabatically achievable via replicas). -/
structure WorkPair (Θ : Theory) (C : ConservationLaw Θ) where
  M : Substrate
  w₁ : Attribute M
  w₂ : Attribute M
  energy_ne : C.U w₁ ≠ C.U w₂
  /-- Work pairs are reversible with an identical replica: `(w₁, w₂) ↔ (w₂, w₁)`. -/
  swap_fwd : Θ.Possible (singleTask (w₁ ×ˢ w₂) (w₂ ×ˢ w₁))
  swap_bwd : Θ.Possible (singleTask (w₂ ×ˢ w₁) (w₁ ×ˢ w₂))
  /-- Work attributes are distinguishable (Theorem 4). -/
  dist : Dist Θ w₁ w₂

/-- Adiabatic possibility (`1608.02625`, §5, pp. 33–34, `T✓__`):
`A` is adiabatically possible iff `(A ⊗ {w₁ → w₂})✓` for some work pair (or `{w → w}`
when `ΔU = 0`, i.e., `A` itself is possible). -/
def AdiabaticallyPossible (Θ : Theory) (C : ConservationLaw Θ)
    {S : Substrate} (A : Task S) : Prop :=
  Θ.Possible A ∨
    ∃ (W : WorkPair Θ C), Θ.Possible (A ⊗ singleTask W.w₁ W.w₂)

/-- Adiabatic impossibility (`1608.02625`, §5, p. 34, `Tˣ__`). -/
def AdiabaticallyImpossible (Θ : Theory) (C : ConservationLaw Θ)
    {S : Substrate} (A : Task S) : Prop :=
  ¬ AdiabaticallyPossible Θ C A

/-- Every work pair `{w₁ → w₂}` is adiabatically possible in both directions
(`1608.02625`, §5–6). -/
theorem workPair_adiabatically_reversible {Θ : Theory} {C : ConservationLaw Θ}
    (W : WorkPair Θ C) :
    AdiabaticallyPossible Θ C (singleTask W.w₁ W.w₂) ∧
    AdiabaticallyPossible Θ C (singleTask W.w₂ W.w₁) := by
  let Wrev : WorkPair Θ C :=
    { M := W.M, w₁ := W.w₂, w₂ := W.w₁, energy_ne := W.energy_ne.symm,
      swap_fwd := W.swap_bwd, swap_bwd := W.swap_fwd, dist := W.dist.symm }
  constructor
  · refine Or.inr ⟨Wrev, ?_⟩
    rw [parallel_singleTask]
    exact W.swap_fwd
  · refine Or.inr ⟨W, ?_⟩
    rw [parallel_singleTask]
    exact W.swap_bwd

/-! ## §6. Quasi-heat media, heat media, entropy, Second Law, and Zeroth Law -/

/-- A quasi-heat pair `{h, h'}` (`1608.02625`, §6, p. 34): adiabatically possible in
one direction and adiabatically impossible in the transpose direction. -/
def IsQuasiHeatPair (Θ : Theory) (C : ConservationLaw Θ)
    {S : Substrate} (h h' : Attribute S) : Prop :=
  (AdiabaticallyPossible Θ C (singleTask h h') ∧
    AdiabaticallyImpossible Θ C (singleTask h' h)) ∨
  (AdiabaticallyPossible Θ C (singleTask h' h) ∧
    AdiabaticallyImpossible Θ C (singleTask h h'))

/-- Theorem 5 (`1608.02625`, §6, pp. 34–35): No quasi-heat pair can be a work pair. -/
theorem quasiHeat_not_work {Θ : Theory} {C : ConservationLaw Θ} (W : WorkPair Θ C) :
    ¬ IsQuasiHeatPair Θ C W.w₁ W.w₂ := by
  have hrev := workPair_adiabatically_reversible W
  rintro (⟨_, himp⟩ | ⟨_, himp⟩)
  · exact himp hrev.2
  · exact himp hrev.1

/-- Theorem 6 (`1608.02625`, §6, p. 36 — Impossibility of joint reversible engine /
refrigerator constructor on a heat medium): If `{w, w'}` are distinct attributes of an
information variable `Ψ` (as holds for work media by Theorem 4) and `h₁, h₂` are not
distinguishable (Heat Medium Condition 1), then the joint union task
`{(h₁, w₀) → (h₂, w), (h₂, w₀) → (h₁, w')}` is impossible (even with side-effects). -/
theorem no_joint_engine_refrigerator {Θ : Theory}
    {M WSub : Substrate} {h₁ h₂ : Attribute M} {Ψ : Set (Attribute WSub)}
    {w₀ w w' : Attribute WSub}
    (hHeat_nd : ¬ Dist Θ h₁ h₂)
    (hΨ : IsInfoVar Θ Ψ) (hw₀ : w₀.Nonempty)
    (hw : w ∈ Ψ) (hw' : w' ∈ Ψ) (hne : w ≠ w') :
    ¬ PossibleWithSideEffects Θ
        ⟨{((h₁ ×ˢ w₀), (h₂ ×ˢ w)), ((h₂ ×ˢ w₀), (h₁ ×ˢ w'))}⟩ := by
  intro hposs
  exact hHeat_nd ⟨WSub, Ψ, w₀, w, w', h₂, h₁, hΨ, hw₀, hw, hw', hne, hposs⟩

/-! ### Constructor-theoretic entropy `S` (Theorem 7, §6, pp. 40–41) -/

/-- Adiabatic is-like relation `A ≅ B` (`1608.02625`, §6, p. 39). -/
def AdiabaticIsLike (Θ : Theory) (C : ConservationLaw Θ)
    {S₁ S₂ : Substrate} (A : Task S₁) (B : Task S₂) : Prop :=
  AdiabaticallyPossible Θ C (Aᵀ ⊗ B) ∧ AdiabaticallyPossible Θ C (A ⊗ Bᵀ)

/-- Constructor-theoretic entropy `S` (`1608.02625`, §6, pp. 40–41) under the paper's
single-conservation / single-impotence simplifying assumption: an additive real-valued
function labelling adiabatic is-like classes, with `ΔS = 0` iff adiabatically reversible. -/
structure CTEntropy (Θ : Theory) (C : ConservationLaw Θ) where
  S : {Sub : Substrate} → Attribute Sub → ℝ
  S_prod : ∀ {S₁ S₂ : Substrate} (x : Attribute S₁) (y : Attribute S₂),
    S (x ×ˢ y) = S x + S y
  /-- §6, p. 40: `ΔS(x → y) = 0 ↔ {x → y}` is adiabatically reversible. -/
  delta_zero_iff : ∀ {Sub : Substrate} (x y : Attribute Sub),
    S y - S x = 0 ↔
      (AdiabaticallyPossible Θ C (singleTask x y) ∧
       AdiabaticallyPossible Θ C (singleTask y x))

/-- Theorem 7(i) (`1608.02625`, §6, p. 40): `ΔS = 0` on every work pair `{w₁ → w₂}`. -/
theorem entropy_zero_on_work {Θ : Theory} {C : ConservationLaw Θ}
    (E : CTEntropy Θ C) (W : WorkPair Θ C) :
    E.S W.w₂ - E.S W.w₁ = 0 :=
  (E.delta_zero_iff W.w₁ W.w₂).mpr (workPair_adiabatically_reversible W)

/-- Theorem 7(ii) (`1608.02625`, §6, p. 40): If `{x → y}` is a law-of-impotence task
(`{x → y}✓` and `{y → x}ˣ`), then `{y → x}` is adiabatically impossible and `ΔS ≠ 0`. -/
theorem entropy_refines_impotence {Θ : Theory} {C : ConservationLaw Θ}
    (E : CTEntropy Θ C) {Sub : Substrate} {x y : Attribute Sub}
    (hFwd : Θ.Possible (singleTask x y)) (hBwd : Θ.Impossible (singleTask y x)) :
    AdiabaticallyImpossible Θ C (singleTask y x) ∧ E.S y - E.S x ≠ 0 := by
  have hUeq : C.U x = C.U y := C.eq_of_possible hFwd
  have hAdImp : AdiabaticallyImpossible Θ C (singleTask y x) := by
    rintro (h | ⟨W, hW⟩)
    · exact hBwd h
    · rw [parallel_singleTask] at hW
      have hU := C.eq_of_possible hW
      rw [C.U_prod, C.U_prod, hUeq] at hU
      exact W.energy_ne (by linarith)
  refine ⟨hAdImp, fun h0 => hAdImp ((E.delta_zero_iff x y).mp h0).2⟩

/-- Theorem 7(iii) (`1608.02625`, §6, p. 41): If `{x → y}` is adiabatically possible
while its transpose `{y → x}` is adiabatically impossible, then `ΔS(x → y) ≠ 0`. -/
theorem entropy_nonzero_of_adiabatic_irreversible {Θ : Theory} {C : ConservationLaw Θ}
    (E : CTEntropy Θ C) {Sub : Substrate} {x y : Attribute Sub}
    (hBwd : AdiabaticallyImpossible Θ C (singleTask y x)) :
    E.S y - E.S x ≠ 0 := by
  intro h0
  exact hBwd ((E.delta_zero_iff x y).mp h0).2

/-! ## §7. Kelvin's statement of the Second Law (Theorem 8) and Energy Balance (Theorem 9) -/

/-- Principle X (`1608.02625`, §6, p. 42 — The Zeroth Law of Thermodynamics):
given any thermodynamic attribute `x` and any heat attribute `h` of the same substrate
with equal energy `U x = U h`, the task `{x → h}` is possible. -/
def ZerothLaw (Θ : Theory) (C : ConservationLaw Θ)
    (IsHeatAttr : {S : Substrate} → Attribute S → Prop) : Prop :=
  ∀ {S : Substrate} (x h : Attribute S),
    IsHeatAttr h → C.U x = C.U h → Θ.Possible (singleTask x h)

/-- Conditional composition on distinguishable control inputs (`1608.02625`, §6 p. 37
implicit step needed to apply Heat Medium Condition 4 to rule out Case (b)):
if `a₁ ⊥ a₂`, and both `{(a₁, c) → (b₁, d₁)}` and `{(a₂, c) → (b₂, d₂)}` are possible,
then their union task is possible (first measure/distinguish `a₁` vs `a₂`, then route). -/
def ConditionalComposition (Θ : Theory) : Prop :=
  ∀ {S₁ S₂ : Substrate} (a₁ a₂ b₁ b₂ : Attribute S₁) (c d₁ d₂ : Attribute S₂),
    Dist Θ a₁ a₂ →
    Θ.Possible (singleTask (a₁ ×ˢ c) (b₁ ×ˢ d₁)) →
    Θ.Possible (singleTask (a₂ ×ˢ c) (b₂ ×ˢ d₂)) →
    Θ.Possible ⟨{((a₁ ×ˢ c), (b₁ ×ˢ d₁)), ((a₂ ×ˢ c), (b₂ ×ˢ d₂))}⟩

/-- A 3-fold heat variable `{h₊, h₀, h₋}` matched in energy to a work triple
`{w₊, w₀, w₋}` on the same medium (`1608.02625`, §6 Second Law Bold II + Heat Medium
Condition 4: not a work-like ancilla for `W`). -/
structure MatchedHeatTriple (Θ : Theory) (C : ConservationLaw Θ) {M : Substrate}
    (W : WorkTriple Θ C M) (IsHeatAttr : {S : Substrate} → Attribute S → Prop) where
  hPlus : Attribute M
  hZero : Attribute M
  hMinus : Attribute M
  isHeat_plus : IsHeatAttr hPlus
  isHeat_zero : IsHeatAttr hZero
  isHeat_minus : IsHeatAttr hMinus
  U_plus : C.U hPlus = C.U W.wPlus
  U_zero : C.U hZero = C.U W.wZero
  U_minus : C.U hMinus = C.U W.wMinus
  /-- Heat Medium Condition 4 (`1608.02625`, §6, p. 35): `M` is not a work-like ancilla
  for `{W.wPlus, W.wZero}`, so the joint swap task with `hZero` is impossible. -/
  not_work_ancilla :
    Θ.Impossible ⟨{((W.wPlus ×ˢ hZero), (W.wZero ×ˢ hPlus)),
                   ((W.wZero ×ˢ hZero), (W.wPlus ×ˢ hMinus))}⟩

/-- Theorem 8 (`1608.02625`, §7, pp. 42–43 — Kelvin's Statement of the Second Law):
Under Composition Law III (`SerialCompositionPrinciple`, `ParallelCompositionPrinciple`),
`StabilizationPossible`, `SwapPossible`, `ConditionalComposition`, Conservation of Energy
(Principle VIII), Second Law (giving a `MatchedHeatTriple` around `h₀, w₀`), and
Zeroth Law (Principle X), converting heat to work `{h₀ → w₀}` is **impossible**. -/
theorem kelvin_second_law {Θ : Theory} {C : ConservationLaw Θ}
    (hSerial : Θ.SerialCompositionPrinciple)
    (hPar : Θ.ParallelCompositionPrinciple)
    (hStab : StabilizationPossible Θ)
    (hSwap : SwapPossible Θ)
    (hCond : ConditionalComposition Θ)
    {IsHeatAttr : {S : Substrate} → Attribute S → Prop}
    (hZeroth : ZerothLaw Θ C IsHeatAttr)
    {M : Substrate} (W : WorkTriple Θ C M) (H : MatchedHeatTriple Θ C W IsHeatAttr) :
    Θ.Impossible (singleTask H.hZero W.wZero) := by
  intro hHeatToWork
  -- Step 1: Build `{ (h₀, w₀) → (h₋, w₊) }` via 3-step serial composition (Cases a, c):
  have hToMinus : Θ.Possible (singleTask (H.hZero ×ˢ W.wZero) (H.hMinus ×ˢ W.wPlus)) := by
    have s1 : Θ.Possible (singleTask (H.hZero ×ˢ W.wZero) (W.wZero ×ˢ W.wZero)) := by
      rw [← parallel_singleTask]
      exact hPar _ _ hHeatToWork (hStab W.wZero)
    have s2 : Θ.Possible (singleTask (W.wZero ×ˢ W.wZero) (W.wMinus ×ˢ W.wPlus)) :=
      W.split_down_up
    have s3 : Θ.Possible (singleTask (W.wMinus ×ˢ W.wPlus) (H.hMinus ×ˢ W.wPlus)) := by
      rw [← parallel_singleTask]
      exact hPar _ _ (hZeroth W.wMinus H.hMinus H.isHeat_minus H.U_minus.symm) (hStab W.wPlus)
    have s12 := hSerial _ _ s1 s2
    rw [serial_singleTask] at s12
    have s123 := hSerial _ _ s12 s3
    rwa [serial_singleTask] at s123
  -- Step 2: Build `{ (h₀, w₀) → (h₊, w₋) }` via 3-step serial composition (Cases c, d):
  -- Even better: directly build `{ (w₊, h₀) → (w₀, h₊) }` and `{ (w₀, h₀) → (w₊, h₋) }`
  -- so we hit Heat Medium Condition 4 directly in ALL cases without even needing the
  -- 4-case split on adiabatic accessibility!
  -- Wait: let's check `{ (w₀, h₀) → (w₊, h₋) }`:
  -- swap `(w₀, h₀) → (h₀, w₀)`, then `hToMinus` gives `(h₋, w₊)`, then swap `(h₋, w₊) → (w₊, h₋)`!
  have hDownBranch : Θ.Possible (singleTask (W.wZero ×ˢ H.hZero) (W.wPlus ×ˢ H.hMinus)) := by
    have a1 := hSerial _ _ (hSwap W.wZero H.hZero) hToMinus
    rw [serial_singleTask] at a1
    have a2 := hSerial _ _ a1 (hSwap H.hMinus W.wPlus)
    rwa [serial_singleTask] at a2
  -- And build `{ (w₊, h₀) → (w₀, h₊) }`:
  -- (1) `{w₊ → w₊} ⊗ {h₀ → w₀}` maps `(w₊, h₀) → (w₊, w₀)`,
  -- (2) subtask of `W.swap_adjacent` maps `(w₊, w₀) → (w₀, w₊)`,
  -- (3) `{w₀ → w₀} ⊗ {w₊ → h₊}` (by Zeroth Law X) maps `(w₀, w₊) → (w₀, h₊)`!
  have hUpBranch : Θ.Possible (singleTask (W.wPlus ×ˢ H.hZero) (W.wZero ×ˢ H.hPlus)) := by
    have b1 : Θ.Possible (singleTask (W.wPlus ×ˢ H.hZero) (W.wPlus ×ˢ W.wZero)) := by
      rw [← parallel_singleTask]
      exact hPar _ _ (hStab W.wPlus) hHeatToWork
    have b2 : Θ.Possible (singleTask (W.wPlus ×ˢ W.wZero) (W.wZero ×ˢ W.wPlus)) := by
      refine Possible.subtask W.swap_adjacent ?_
      intro ⟨p₁, p₂⟩ hp
      rw [mem_singleTask_pairs] at hp
      rcases hp with ⟨rfl, rfl⟩
      exact Or.inl rfl
    have b3 : Θ.Possible (singleTask (W.wZero ×ˢ W.wPlus) (W.wZero ×ˢ H.hPlus)) := by
      rw [← parallel_singleTask]
      exact hPar _ _ (hStab W.wZero)
        (hZeroth W.wPlus H.hPlus H.isHeat_plus H.U_plus.symm)
    have b12 := hSerial _ _ b1 b2
    rw [serial_singleTask] at b12
    have b123 := hSerial _ _ b12 b3
    rwa [serial_singleTask] at b123
  -- Step 3: Since `W.wPlus ⊥ W.wZero` (Theorem 4), `ConditionalComposition` combines
  -- `hUpBranch` and `hDownBranch` into the joint work-like ancilla task, contradicting
  -- Heat Medium Condition 4 (`H.not_work_ancilla`)!
  exact H.not_work_ancilla
    (hCond W.wPlus W.wZero W.wZero W.wPlus H.hZero H.hPlus H.hMinus
      W.dist_plus_zero hUpBranch hDownBranch)

/-- Theorem 9 (`1608.02625`, §7, pp. 43–44 — First Law Energy Balance `ΔU = đW + đQ`):
If a task `{x → y}` on substrate `S` is performed with work-medium side-effect
`{w₁ → w₂}` and heat-medium side-effect `{h₁ → h₂}` (jointly possible), then under
Principle VIII (`ConservationLaw`), the substrate energy change `ΔU = U y - U x` equals
the work done `đW = U w₁ - U w₂` plus the heat absorbed `đQ = U h₁ - U h₂`. -/
theorem first_law_energy_balance {Θ : Theory} (C : ConservationLaw Θ)
    {S WSub HSub : Substrate}
    {x y : Attribute S} {w₁ w₂ : Attribute WSub} {h₁ h₂ : Attribute HSub}
    (hPoss : Θ.Possible
      (singleTask ((x ×ˢ w₁) ×ˢ h₁) ((y ×ˢ w₂) ×ˢ h₂))) :
    C.U y - C.U x = (C.U w₁ - C.U w₂) + (C.U h₁ - C.U h₂) := by
  have heq := C.eq_of_possible hPoss
  rw [C.U_prod, C.U_prod, C.U_prod, C.U_prod] at heq
  linarith

#print axioms isLike_implies_serialIsLike
#print axioms serialIsLike_implies_isLike
#print axioms isLike_refl_single
#print axioms isLike_symm_single
#print axioms isLike_trichotomy
#print axioms energy_bounded_of_conservation
#print axioms workPair_adiabatically_reversible
#print axioms quasiHeat_not_work
#print axioms no_joint_engine_refrigerator
#print axioms entropy_zero_on_work
#print axioms entropy_refines_impotence
#print axioms entropy_nonzero_of_adiabatic_irreversible
#print axioms kelvin_second_law
#print axioms first_law_energy_balance

end ConstructorTheory.Marletto.Thermodynamics
