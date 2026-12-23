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
public import Mathlib.Tactic.Ring

/-!
# Constructor Theory of Time (Deutsch & Marletto, arXiv:2505.08692)

Formalization of David Deutsch and Chiara Marletto, *Constructor theory of time*,
J. Phys. Commun. 10 (2026), 115003 (`arXiv:2505.08692`, v3 June 2026).

## Contents
- §3, Eqs. (4)–(5): Uniform vs. pointwise possibility over a family of substrates,
  with a concrete separation model (`uniform_implies_pointwise`,
  `pointwise_not_implies_uniform`).
- §4: Isolated substrates and static attributes (`IsolatedTheory`, `StaticAttr`).
- §5: Possibility of the null task (`null_task_possible_of_disjoint`) under
  `SerialCompositionPrinciple`, and the null-constructor structure (`NullConstructor`).
  (Note: `ConstructorTheory.Task.empty S` is per-substrate, whereas D&M §5's null task
  has no substrate; `Possible.empty_of_nonempty` already derives it from any constructor
  on `S`.)
- §6, Eqs. (8)–(9): Timers (`Timer`), duration comparison (`SameDuration`,
  `ShorterDuration`), proof that `SameDuration` is an equivalence relation under the
  timer-family conditions, strict asymmetry of `ShorterDuration`, and synchrony of
  identical isolated timers (`identical_timers_synchrony`).
- §7, Eqs. (10)–(11): Timer-relative dynamics (`TimerDynamics`) and uniqueness of
  the limiting rate of change (`dynamics_rate_unique`).
-/

@[expose] public section

namespace ConstructorTheory.Marletto.Time

open ConstructorTheory
open ConstructorTheory.Task
open ConstructorTheory.Theory
open ConstructorTheory.Marletto.Information

/-! ## §3. Uniform vs. pointwise possibility (Eqs. (4)–(5)) -/

/-- Uniform possibility over a family of tasks on a substrate `S` (`2505.08692`, §3, eq. (4)):
a single constructor performs all tasks in the family. -/
def UniformlyPossible (Θ : Theory) {S : Substrate} {ι : Type} (T : ι → Task S) : Prop :=
  ∃ C : Θ.Constructor S, ∀ i : ι, Θ.Performs C (T i)

/-- Pointwise possibility over a family of tasks (`2505.08692`, §3, eq. (5)):
each task in the family has some constructor (possibly depending on `i`). -/
def PointwisePossible (Θ : Theory) {S : Substrate} {ι : Type} (T : ι → Task S) : Prop :=
  ∀ i : ι, Θ.Possible (T i)

/-- Uniform possibility implies pointwise possibility (`2505.08692`, §3). -/
theorem uniform_implies_pointwise {Θ : Theory} {S : Substrate} {ι : Type} {T : ι → Task S}
    (h : UniformlyPossible Θ T) : PointwisePossible Θ T := by
  rcases h with ⟨C, hC⟩
  exact fun i => ⟨C, hC i⟩

/-- Pointwise possibility does NOT imply uniform possibility (`2505.08692`, §3, eqs. (4)–(6)):
countermodel on `Bool` where one constructor performs `{false → true}` and another performs
`{true → false}`, but no single constructor performs both. -/
theorem pointwise_not_implies_uniform :
    ∃ (Θ : Theory) (T : Bool → Task Bool),
      PointwisePossible Θ T ∧ ¬ UniformlyPossible Θ T := by
  let Θ : Theory :=
    { Constructor := fun S => PLift (S = Bool) × Bool
      performs := fun {S} ⟨⟨h⟩, b⟩ => by
        subst h
        exact if b then {({false}, {true})} else {({true}, {false})} }
  let T : Bool → Task Bool := fun b =>
    if b then singleTask {false} {true} else singleTask {true} {false}
  refine ⟨Θ, T, ?_, ?_⟩
  · intro b
    cases b
    · exact ⟨(⟨rfl⟩, false), Set.Subset.rfl⟩
    · exact ⟨(⟨rfl⟩, true), Set.Subset.rfl⟩
  · rintro ⟨⟨⟨hEq⟩, C⟩, hC⟩
    cases hEq
    cases C
    · have h := hC true (Set.mem_singleton _)
      simp only [Θ] at h
      have h1 : ({false} : Set Bool) = {true} := (Prod.mk.inj h).1
      have hmem : false ∈ ({true} : Set Bool) := h1 ▸ Set.mem_singleton false
      simp at hmem
    · have h := hC false (Set.mem_singleton _)
      simp only [Θ] at h
      have h1 : ({true} : Set Bool) = {false} := (Prod.mk.inj h).1
      have hmem : true ∈ ({false} : Set Bool) := h1 ▸ Set.mem_singleton true
      simp at hmem

/-! ## §4. Isolation and static attributes -/

/-- An isolated-evolution theory (`2505.08692`, §4) distinguishes autonomous (isolated)
transformations from general constructor-assisted tasks. -/
structure IsolatedTheory (Θ : Theory) where
  /-- `IsolatedPossible A` means task `A` can occur autonomously when the substrate is
  isolated (without an external constructor acting on it). -/
  IsolatedPossible : {S : Substrate} → Task S → Prop
  /-- Every autonomously possible task is possible in `Θ`. -/
  toPossible : ∀ {S : Substrate} {A : Task S}, IsolatedPossible A → Θ.Possible A

/-- An attribute `x` of an isolated substrate `S` is *static* (`2505.08692`, §4) if it
is impossible for `S` while isolated to change from `x` to any disjoint nonempty
attribute `y`. -/
def StaticAttr {Θ : Theory} (I : IsolatedTheory Θ) {S : Substrate} (x : Attribute S) : Prop :=
  ∀ y : Attribute S, y.Nonempty → Disjoint x y → ¬ I.IsolatedPossible (singleTask x y)

/-! ## §5. Possibility of the null task and null constructors -/

/-- §5 (`2505.08692`, p. 7): If `{a → b}` and `{c → d}` are possible on `S` with
nonempty disjoint `b` and `c`, their serial composite is `Task.empty S`, so
`Task.empty S` is possible under `SerialCompositionPrinciple`.
(In `Basic.lean`, `b ≠ c` already suffices; `b.Nonempty` and `Disjoint b c` imply `b ≠ c`.) -/
theorem null_task_possible_of_disjoint {Θ : Theory}
    (hSerial : Θ.SerialCompositionPrinciple)
    {S : Substrate} {a b c d : Attribute S}
    (hb : b.Nonempty) (hdisj : Disjoint b c)
    (h1 : Θ.Possible (singleTask a b)) (h2 : Θ.Possible (singleTask c d)) :
    Θ.Possible (Task.empty S) := by
  have hcomp : singleTask a b ⊚ singleTask c d = Task.empty S := by
    apply Task.ext
    ext ⟨x, z⟩
    simp only [mem_serial_pairs, mem_singleTask_pairs, mem_empty_pairs, iff_false]
    rintro ⟨y, ⟨_, hyb⟩, ⟨hyc, _⟩⟩
    rcases hb with ⟨s, hsb⟩
    have hsc : s ∈ c := hyc ▸ hyb ▸ hsb
    exact Set.disjoint_left.mp hdisj hsb hsc
  rw [← hcomp]
  exact hSerial (singleTask a b) (singleTask c d) h1 h2

/-- A null constructor (`2505.08692`, §5): an isolated substrate with three pairwise
disjoint nonempty attributes `zero` (starting), `running` (intermediate), and `one`
(completed), where `one` is static and distinguishable from `running`, and `zero → one`
occurs autonomously. -/
structure NullConstructor (Θ : Theory) (I : IsolatedTheory Θ) where
  S : Substrate
  zero : Attribute S
  running : Attribute S
  one : Attribute S
  zero_ne : zero.Nonempty
  running_ne : running.Nonempty
  one_ne : one.Nonempty
  disj_zero_running : Disjoint zero running
  disj_zero_one : Disjoint zero one
  disj_running_one : Disjoint running one
  one_static : StaticAttr I one
  running_dist_one : Dist Θ running one
  runs_to_one : I.IsolatedPossible (singleTask zero one)

/-! ## §6. Timers, duration equivalence, and synchrony (Eqs. (8)–(9)) -/

/-- A timer (`2505.08692`, §6) is a null constructor equipped with a distinguishable
halting flag on a sub-substrate (modeled via a Boolean flag projection). -/
structure Timer (Θ : Theory) (I : IsolatedTheory Θ) extends NullConstructor Θ I where
  flagUnraised : Attribute S
  flagRaised : Attribute S
  flag_dist : Dist Θ flagUnraised flagRaised
  running_unraised : running ⊆ flagUnraised
  one_raised : one ⊆ flagRaised

/-- Two timers `C₁, C₂` have the *same duration* (`2505.08692`, §6, eq. (9)) iff
`(0, 0) → (1, 1)` is possible on the jointly isolated composite `C₁ ⊕ C₂`. -/
def SameDuration {Θ : Theory} {I : IsolatedTheory Θ}
    (C₁ C₂ : Timer Θ I) : Prop :=
  I.IsolatedPossible (singleTask (C₁.zero ×ˢ C₂.zero) (C₁.one ×ˢ C₂.one))

/-- `C₁` has strictly *shorter duration* than `C₂` (`2505.08692`, §6, eq. (8)):
the joint composite halts at `(1, R)` and `(0, 0) → (1, 1)` is impossible. -/
def ShorterDuration {Θ : Theory} {I : IsolatedTheory Θ}
    (C₁ C₂ : Timer Θ I) : Prop :=
  I.IsolatedPossible (singleTask (C₁.zero ×ˢ C₂.zero) (C₁.one ×ˢ C₂.running)) ∧
    ¬ SameDuration C₁ C₂

/-- A timer family (`2505.08692`, §6, eqs. (8)–(9)): a collection of timers parameterized
by positive real durations `dur` satisfying D&M conditions (8) and (9). -/
structure TimerFamily (Θ : Theory) (I : IsolatedTheory Θ) (ι : Type) where
  timer : ι → Timer Θ I
  dur : ι → ℝ
  dur_pos : ∀ i, 0 < dur i
  /-- D&M Eq. (9): same duration holds iff their duration labels agree. -/
  eq_iff_sameDuration : ∀ i j, SameDuration (timer i) (timer j) ↔ dur i = dur j
  /-- D&M Eq. (8): strictly shorter duration implies halting at `(1, R)` and not `(1, 1)`. -/
  lt_implies_shorter : ∀ i j, dur i < dur j → ShorterDuration (timer i) (timer j)

/-- §6 (`2505.08692`, eq. (9)): Under the timer-family conditions, `SameDuration` is an
equivalence relation on the family (reflexive, symmetric, transitive), so durations are
labels of its equivalence classes. -/
theorem sameDuration_equivalence {Θ : Theory} {I : IsolatedTheory Θ} {ι : Type}
    (F : TimerFamily Θ I ι) :
    Equivalence (fun i j => SameDuration (F.timer i) (F.timer j)) where
  refl i := (F.eq_iff_sameDuration i i).mpr rfl
  symm {i j} hij := (F.eq_iff_sameDuration j i).mpr ((F.eq_iff_sameDuration i j).mp hij).symm
  trans {i j k} hij hjk :=
    (F.eq_iff_sameDuration i k).mpr
      (((F.eq_iff_sameDuration i j).mp hij).trans ((F.eq_iff_sameDuration j k).mp hjk))

/-- §6 (`2505.08692`, eq. (8)): `ShorterDuration` is irreflexive on a timer family. -/
theorem shorterDuration_irrefl {Θ : Theory} {I : IsolatedTheory Θ} {ι : Type}
    (F : TimerFamily Θ I ι) (i : ι) :
    ¬ ShorterDuration (F.timer i) (F.timer i) := by
  intro h
  exact h.2 ((F.eq_iff_sameDuration i i).mpr rfl)

/-- §6 (`2505.08692`, eq. (8)): `ShorterDuration` is asymmetric on a timer family
(assuming `ShorterDuration i j → dur i < dur j` or using trichotomy of `ℝ`). -/
theorem shorterDuration_asymm {Θ : Theory} {I : IsolatedTheory Θ} {ι : Type}
    (F : TimerFamily Θ I ι)
    (hStrict : ∀ i j, ShorterDuration (F.timer i) (F.timer j) → F.dur i < F.dur j)
    {i j : ι} (hij : ShorterDuration (F.timer i) (F.timer j)) :
    ¬ ShorterDuration (F.timer j) (F.timer i) := by
  intro hji
  exact lt_asymm (hStrict i j hij) (hStrict j i hji)

/-- Synchrony hypothesis for identical isolated substrates (`2505.08692`, §6, p. 10):
determinism + isolation implies that two identically prepared copies of an isolated
substrate `C` evolve identically, so `(x, x) → (y₁, y₂)` is impossible whenever `y₁, y₂`
are disjoint and nonempty (or distinct). -/
def IdenticalIsolationSynchrony {Θ : Theory} (I : IsolatedTheory Θ) : Prop :=
  ∀ {S : Substrate} (x y₁ y₂ : Attribute S),
    I.IsolatedPossible (singleTask (x ×ˢ x) (y₁ ×ˢ y₂)) → y₁ = y₂

/-- §6 (`2505.08692`, p. 10): Under `IdenticalIsolationSynchrony`, two identical isolated
timers cannot transition from `(x, x)` to `(y₁, y₂)` with `y₁ ≠ y₂`. -/
theorem identical_timers_synchrony {Θ : Theory} {I : IsolatedTheory Θ}
    (hSync : IdenticalIsolationSynchrony I)
    (C : Timer Θ I) {x y₁ y₂ : Attribute C.S} (hne : y₁ ≠ y₂) :
    ¬ I.IsolatedPossible (singleTask (x ×ˢ x) (y₁ ×ˢ y₂)) := by
  intro hposs
  exact hne (hSync x y₁ y₂ hposs)

/-! ## §7. Recovery of dynamics from timer-relative increments (Eqs. (10)–(11)) -/

/-- Timer-relative evolution of a real-valued variable `v(λ)` (`2505.08692`, §7, eq. (10)):
for each parameter `λ` and timer `i` with duration `Δλ = F.dur i`, the joint transition
`(attr λ, 0) → (attr (λ + Δλ), 1)` is autonomously possible on `P ⊕ C_i`. -/
structure TimerDynamics {Θ : Theory} {I : IsolatedTheory Θ} {ι : Type}
    (F : TimerFamily Θ I ι) (P : Substrate) where
  attr : ℝ → Attribute P
  val : ℝ → ℝ
  /-- D&M Eq. (10): timer-coupled increment task is possible. -/
  step_possible : ∀ (lam : ℝ) (i : ι),
    I.IsolatedPossible
      (singleTask (attr lam ×ˢ (F.timer i).zero) (attr (lam + F.dur i) ×ˢ (F.timer i).one))

/-- §7 (`2505.08692`, eq. (11)): If the timer-relative difference quotients converge to
rates `r₁` and `r₂` as `Δλ → 0⁺` (over arbitrarily short timers in the family), then
`r₁ = r₂` (uniqueness of the emergent dynamical rate `dv/dλ`). -/
theorem dynamics_rate_unique {Θ : Theory} {I : IsolatedTheory Θ} {ι : Type}
    {F : TimerFamily Θ I ι} {P : Substrate} (D : TimerDynamics F P)
    (lam r₁ r₂ : ℝ)
    (hDense : ∀ δ > 0, ∃ i : ι, F.dur i < δ)
    (h₁ : ∀ ε > 0, ∃ δ > 0, ∀ i : ι, F.dur i < δ →
      |(D.val (lam + F.dur i) - D.val lam) / F.dur i - r₁| < ε)
    (h₂ : ∀ ε > 0, ∃ δ > 0, ∀ i : ι, F.dur i < δ →
      |(D.val (lam + F.dur i) - D.val lam) / F.dur i - r₂| < ε) :
    r₁ = r₂ := by
  by_contra hne
  have hpos : 0 < |r₁ - r₂| / 2 := by
    have : 0 < |r₁ - r₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
    linarith
  rcases h₁ (|r₁ - r₂| / 2) hpos with ⟨δ₁, hδ₁, hε₁⟩
  rcases h₂ (|r₁ - r₂| / 2) hpos with ⟨δ₂, hδ₂, hε₂⟩
  rcases hDense (min δ₁ δ₂) (lt_min hδ₁ hδ₂) with ⟨i, hi⟩
  have h1i := hε₁ i (lt_of_lt_of_le hi (min_le_left δ₁ δ₂))
  have h2i := hε₂ i (lt_of_lt_of_le hi (min_le_right δ₁ δ₂))
  set q := (D.val (lam + F.dur i) - D.val lam) / F.dur i
  have htri : |r₁ - r₂| ≤ |q - r₁| + |q - r₂| := by
    have heq : r₁ - r₂ = (q - r₂) - (q - r₁) := by ring
    rw [heq]
    calc |(q - r₂) - (q - r₁)| ≤ |q - r₂| + |q - r₁| := abs_sub _ _
    _ = |q - r₁| + |q - r₂| := add_comm _ _
  linarith

#print axioms uniform_implies_pointwise
#print axioms pointwise_not_implies_uniform
#print axioms null_task_possible_of_disjoint
#print axioms sameDuration_equivalence
#print axioms shorterDuration_irrefl
#print axioms shorterDuration_asymm
#print axioms identical_timers_synchrony
#print axioms dynamics_rate_unique

end ConstructorTheory.Marletto.Time
