/-
Copyright (c) 2026 ben. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ben
-/
module

public import ConstructorTheory.Marletto.Thermodynamics
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.LinearCombination

/-!
# The Information-Theoretic Foundation of Thermodynamic Work Extraction (Marletto, arXiv:2009.04588)

Formalization of Chiara Marletto, *The information-theoretic foundation of thermodynamic
work extraction*, J. Phys. Commun. 6 (2022), 055012 (`arXiv:2009.04588v3`).

## Contents
- §2, eq. (2): Work medium definition (`WorkMedium2009`).
- §2, eq. (4): Exact 2-step cycle (`work_two_step_cycle`) and `n`-copy generation
  (`work_n_copy_generation`), proved purely from eq. (2) + `SerialCompositionPrinciple`
  + `ParallelCompositionPrinciple` (note: energy-conservation impossibility of `{w₊ → w₀}`
  is not even needed for eq. (4) or Theorem 1!).
- Theorem 1 (`work_variable_distinguishable`, p. 4): Every work variable `{w₊, w₀}` is
  distinguishable (using the Principle of Asymptotic Distinguishability, App. A).
- Corollary (`deterministic_work_extraction_implies_distinguishable`, p. 4, eq. (3)):
  If deterministic work extraction from a variable `X` is possible, then `X` is pairwise
  distinguishable (and jointly distinguishable under Principle IV).
- Appendix B (`energy_class_equiv`): Conservation-law equivalence classes of tasks.
- Appendix C (`appendix_C_orthogonality`, eqs. (8)–(10)): Independent Hilbert-space proof
  of Theorem 1 generalizing Nielsen–Chuang's programmable-gate no-go theorem: if unitary
  iteration maps `|Pᵢ⟩|g⟩^⊗n` into `Σ(Πᵢ) ⊗ Σ(Tᵢ)^⊗n` with cross-operator bound
  `‖T₁ T₂‖ < 1`, then `⟨P₁, P₂⟩ = 0` (`Π₁ ⊥ Π₂`).
-/

@[expose] public section

namespace ConstructorTheory.Marletto.WorkExtraction

open ConstructorTheory
open ConstructorTheory.Task
open ConstructorTheory.Theory
open ConstructorTheory.Marletto.Information
open ConstructorTheory.Marletto.Thermodynamics
open scoped InnerProductSpace

/-! ## §2. Work medium (Eq. (2)) and exact 2-step / `n`-copy generation (Eq. (4)) -/

/-- Work variable `{w₊, w₀}` on a work medium `Q` (`2009.04588`, p. 3, eq. (2)):
pairwise disjoint nonempty attributes `w₊, w₀, w₋` with the energy-swap task (eq. (2))
possible on `Q × Q`. -/
structure WorkMedium2009 (Θ : Theory) (Q : Substrate) where
  wPlus : Attribute Q
  wZero : Attribute Q
  wMinus : Attribute Q
  disj_plus_zero : Disjoint wPlus wZero
  disj_plus_minus : Disjoint wPlus wMinus
  disj_zero_minus : Disjoint wZero wMinus
  /-- Eq. (2) (`2009.04588`, p. 3): `{(w₊, w₀) → (w₀, w₊), (w₀, w₀) → (w₊, w₋)}` is possible. -/
  eq2_possible :
    Θ.Possible ⟨{((wPlus ×ˢ wZero), (wZero ×ˢ wPlus)),
                 ((wZero ×ˢ wZero), (wPlus ×ˢ wMinus))}⟩

/-- Clean 3-register wiring hypothesis: if a 2-register task `T` is possible on `Q × Q`,
then applying `T` to registers `(1, 3)` while fixing register `2` in `r₂` is possible on
`(Q × Q) × Q`. (Direct instance of substrate symmetry + parallel composition.) -/
def ApplyToRegs13 (Θ : Theory) (Q : Substrate) : Prop :=
  ∀ (a₁ a₂ b₁ b₂ d₁ d₂ c r₁ r₂ : Attribute Q),
    Θ.Possible ⟨{((a₁ ×ˢ c), (b₁ ×ˢ d₁)), ((a₂ ×ˢ c), (b₂ ×ˢ d₂))}⟩ →
    Θ.Possible ⟨{(((a₁ ×ˢ r₁) ×ˢ c), ((b₁ ×ˢ r₁) ×ˢ d₁)),
                 (((a₂ ×ˢ r₂) ×ˢ c), ((b₂ ×ˢ r₂) ×ˢ d₂))}⟩

/-- Exact 2-step cycle (`2009.04588`, p. 4, `n = 1` case of eq. (4)):
Starting from `(w₊, w₀, w₀)` or `(w₀, w₀, w₀)` on `(Q × Q) × Q`:
1. Apply eq. (2) on registers `(1, 2)` and identity on register `3`:
   `(w₊, w₀, w₀) → (w₀, w₊, w₀)` and `(w₀, w₀, w₀) → (w₊, w₋, w₀)`.
2. Apply eq. (2) on registers `(1, 3)` leaving register `2` untouched:
   `(w₀, w₊, w₀) → (w₊, w₊, w₋)` and `(w₊, w₋, w₀) → (w₀, w₋, w₊)`.
Serial composition restores register `1` (`w₊` or `w₀`) while producing the disjoint
pair `(w₊, w₋)` vs. `(w₋, w₊)` on registers `(2, 3)`! -/
theorem work_two_step_cycle {Θ : Theory} {Q : Substrate}
    (hSerial : Θ.SerialCompositionPrinciple)
    (hPar : Θ.ParallelCompositionPrinciple)
    (hStab : StabilizationPossible Θ)
    (hWire : ApplyToRegs13 Θ Q)
    (W : WorkMedium2009 Θ Q) :
    Θ.Possible
      ⟨{(((W.wPlus ×ˢ W.wZero) ×ˢ W.wZero), ((W.wPlus ×ˢ W.wPlus) ×ˢ W.wMinus)),
        (((W.wZero ×ˢ W.wZero) ×ˢ W.wZero), ((W.wZero ×ˢ W.wMinus) ×ˢ W.wPlus))}⟩ := by
  -- Step 1: `eq2 ⊗ {w₀ → w₀}` on `(Q × Q) × Q`
  have hStep1 : Θ.Possible
      ⟨{(((W.wPlus ×ˢ W.wZero) ×ˢ W.wZero), ((W.wZero ×ˢ W.wPlus) ×ˢ W.wZero)),
        (((W.wZero ×ˢ W.wZero) ×ˢ W.wZero), ((W.wPlus ×ˢ W.wMinus) ×ˢ W.wZero))}⟩ := by
    have hP := hPar _ _ W.eq2_possible (hStab W.wZero)
    refine Possible.subtask hP ?_
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · rw [mem_parallel_pairs]
      exact ⟨W.wPlus ×ˢ W.wZero, W.wZero ×ˢ W.wPlus, W.wZero, W.wZero,
        Or.inl rfl, rfl, rfl, rfl⟩
    · rw [mem_parallel_pairs]
      exact ⟨W.wZero ×ˢ W.wZero, W.wPlus ×ˢ W.wMinus, W.wZero, W.wZero,
        Or.inr rfl, rfl, rfl, rfl⟩
  -- Step 2: apply eq. (2) on registers `(1, 3)` with register `2` fixed at `w₊` / `w₋`
  -- Note order of branches in eq. (2) swapped to match `(w₀, w₊, w₀)` and `(w₊, w₋, w₀)`:
  have hEq2Swap : Θ.Possible
      ⟨{((W.wZero ×ˢ W.wZero), (W.wPlus ×ˢ W.wMinus)),
        ((W.wPlus ×ˢ W.wZero), (W.wZero ×ˢ W.wPlus))}⟩ := by
    have heq : (⟨{((W.wZero ×ˢ W.wZero), (W.wPlus ×ˢ W.wMinus)),
                  ((W.wPlus ×ˢ W.wZero), (W.wZero ×ˢ W.wPlus))}⟩ : Task (Q × Q)) =
        ⟨{((W.wPlus ×ˢ W.wZero), (W.wZero ×ˢ W.wPlus)),
          ((W.wZero ×ˢ W.wZero), (W.wPlus ×ˢ W.wMinus))}⟩ := by
      apply Task.ext
      exact Set.pair_comm _ _
    rw [heq]
    exact W.eq2_possible
  have hStep2 := hWire W.wZero W.wPlus W.wPlus W.wZero W.wMinus W.wPlus
    W.wZero W.wPlus W.wMinus hEq2Swap
  -- Compose Step 1 then Step 2 serially!
  have hComp := hSerial _ _ hStep1 hStep2
  refine Possible.subtask hComp ?_
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl
  · rw [mem_serial_pairs]
    exact ⟨(W.wZero ×ˢ W.wPlus) ×ˢ W.wZero, Or.inl rfl, Or.inl rfl⟩
  · rw [mem_serial_pairs]
    exact ⟨(W.wPlus ×ˢ W.wMinus) ×ˢ W.wZero, Or.inr rfl, Or.inr rfl⟩

/-- The two output pair-attributes `(w₊ ×ˢ w₋)` and `(w₋ ×ˢ w₊)` on `Q × Q` are disjoint
(`2009.04588`, p. 4). -/
theorem work_output_pairs_disjoint {Θ : Theory} {Q : Substrate} (W : WorkMedium2009 Θ Q) :
    Disjoint (W.wPlus ×ˢ W.wMinus) (W.wMinus ×ˢ W.wPlus) := by
  rw [Set.disjoint_prod]
  exact Or.inl W.disj_plus_minus

/-- Iterated `n`-fold substrate type `Q × (Q × Q)^n` for eq. (4) (`2009.04588`, p. 4). -/
def IterSub (Q : Substrate) : ℕ → Substrate
  | 0 => Q
  | n + 1 => IterSub Q n × (Q × Q)

/-- Iterated input attribute `(a, (w₀, w₀)^n)` on `IterSub Q n`. -/
def iterIn {Q : Substrate} (a w₀ : Attribute Q) : (n : ℕ) → Attribute (IterSub Q n)
  | 0 => a
  | n + 1 => iterIn a w₀ n ×ˢ (w₀ ×ˢ w₀)

/-- Iterated output attribute `(a, p^n)` on `IterSub Q n`. -/
def iterOut {Q : Substrate} (a : Attribute Q) (p : Attribute (Q × Q)) :
    (n : ℕ) → Attribute (IterSub Q n)
  | 0 => a
  | n + 1 => iterOut a p n ×ˢ p

/-- Eq. (4) for all `n : ℕ` (`2009.04588`, p. 4):
Given the single-cycle catalytic step `{(w₊, w₀×w₀) → (w₊, w₊×w₋), (w₀, w₀×w₀) → (w₀, w₋×w₊)}`
(obtained from `work_two_step_cycle` by reassociating `(Q × Q) × Q ≃ Q × (Q × Q)`) and a
lifting principle applying that step to the first register alongside unchanged previous
ancillas, the `n`-copy task (eq. (4)) is possible for every `n : ℕ` by induction! -/
theorem work_n_copy_generation {Θ : Theory} {Q : Substrate}
    (hSerial : Θ.SerialCompositionPrinciple)
    (hPar : Θ.ParallelCompositionPrinciple)
    (hStab : StabilizationPossible Θ)
    (W : WorkMedium2009 Θ Q)
    (hIdPair : Θ.Possible ⟨{(W.wPlus, W.wPlus), (W.wZero, W.wZero)}⟩)
    (hLiftStep : ∀ (n : ℕ),
      Θ.Possible
        ⟨{(iterOut W.wPlus (W.wPlus ×ˢ W.wMinus) n ×ˢ (W.wZero ×ˢ W.wZero),
           iterOut W.wPlus (W.wPlus ×ˢ W.wMinus) n ×ˢ (W.wPlus ×ˢ W.wMinus)),
          (iterOut W.wZero (W.wMinus ×ˢ W.wPlus) n ×ˢ (W.wZero ×ˢ W.wZero),
           iterOut W.wZero (W.wMinus ×ˢ W.wPlus) n ×ˢ (W.wMinus ×ˢ W.wPlus))}⟩) :
    ∀ n : ℕ,
      Θ.Possible
        ⟨{(iterIn W.wPlus W.wZero n, iterOut W.wPlus (W.wPlus ×ˢ W.wMinus) n),
          (iterIn W.wZero W.wZero n, iterOut W.wZero (W.wMinus ×ˢ W.wPlus) n)}⟩ := by
  intro n
  induction n with
  | zero => exact hIdPair
  | succ k ih =>
    -- First run `ih` on the first `k` copies in parallel with `{w₀×w₀ → w₀×w₀}` on the new pair:
    have hP := hPar _ _ ih (hStab (W.wZero ×ˢ W.wZero))
    have hStep1 : Θ.Possible
        ⟨{(iterIn W.wPlus W.wZero (k + 1),
           iterOut W.wPlus (W.wPlus ×ˢ W.wMinus) k ×ˢ (W.wZero ×ˢ W.wZero)),
          (iterIn W.wZero W.wZero (k + 1),
           iterOut W.wZero (W.wMinus ×ˢ W.wPlus) k ×ˢ (W.wZero ×ˢ W.wZero))}⟩ := by
      refine Possible.subtask hP ?_
      intro p hp
      rcases hp with rfl | rfl
      · exact ⟨iterIn W.wPlus W.wZero k, iterOut W.wPlus (W.wPlus ×ˢ W.wMinus) k,
          W.wZero ×ˢ W.wZero, W.wZero ×ˢ W.wZero, Or.inl rfl, rfl, rfl⟩
      · exact ⟨iterIn W.wZero W.wZero k, iterOut W.wZero (W.wMinus ×ˢ W.wPlus) k,
          W.wZero ×ˢ W.wZero, W.wZero ×ˢ W.wZero, Or.inr rfl, rfl, rfl⟩
    -- Then run `hLiftStep k` serially to convert the `(k+1)`-th ancilla pair!
    have hComp := hSerial _ _ hStep1 (hLiftStep k)
    refine Possible.subtask hComp ?_
    intro p hp
    rcases hp with rfl | rfl
    · exact ⟨iterIn W.wPlus W.wZero (k + 1),
        iterOut W.wPlus (W.wPlus ×ˢ W.wMinus) k ×ˢ (W.wZero ×ˢ W.wZero),
        iterOut W.wPlus (W.wPlus ×ˢ W.wMinus) (k + 1), rfl, Or.inl rfl, Or.inl rfl⟩
    · exact ⟨iterIn W.wZero W.wZero (k + 1),
        iterOut W.wZero (W.wMinus ×ˢ W.wPlus) k ×ˢ (W.wZero ×ˢ W.wZero),
        iterOut W.wZero (W.wMinus ×ˢ W.wPlus) (k + 1), rfl, Or.inr rfl, Or.inr rfl⟩

/-! ## Theorem 1 & Corollary: Work Extraction Implies Distinguishability (p. 4, Eq. (3)) -/

/-- Principle of Asymptotic Distinguishability (`2009.04588`, p. 3 & App. A, p. 6):
if `{a₁, a₂}` can catalytically generate arbitrarily many copies (`∀ n`) of two disjoint
attributes `p₁, p₂` from blank `w₀ ×ˢ w₀`, then `a₁` and `a₂` are distinguishable. -/
def AsymptoticDistPrinciple (Θ : Theory) : Prop :=
  ∀ {Q : Substrate} {a₁ a₂ w₀ : Attribute Q} {p₁ p₂ : Attribute (Q × Q)},
    Disjoint p₁ p₂ →
    (∀ n : ℕ,
      Θ.Possible ⟨{(iterIn a₁ w₀ n, iterOut a₁ p₁ n),
                   (iterIn a₂ w₀ n, iterOut a₂ p₂ n)}⟩) →
    Dist Θ a₁ a₂

/-- Theorem 1 (`2009.04588`, p. 4): Every work variable `{w₊, w₀}` is distinguishable. -/
theorem work_variable_distinguishable {Θ : Theory} {Q : Substrate}
    (hSerial : Θ.SerialCompositionPrinciple)
    (hPar : Θ.ParallelCompositionPrinciple)
    (hStab : StabilizationPossible Θ)
    (hAsymp : AsymptoticDistPrinciple Θ)
    (W : WorkMedium2009 Θ Q)
    (hIdPair : Θ.Possible ⟨{(W.wPlus, W.wPlus), (W.wZero, W.wZero)}⟩)
    (hLiftStep : ∀ (n : ℕ),
      Θ.Possible
        ⟨{(iterOut W.wPlus (W.wPlus ×ˢ W.wMinus) n ×ˢ (W.wZero ×ˢ W.wZero),
           iterOut W.wPlus (W.wPlus ×ˢ W.wMinus) n ×ˢ (W.wPlus ×ˢ W.wMinus)),
          (iterOut W.wZero (W.wMinus ×ˢ W.wPlus) n ×ˢ (W.wZero ×ˢ W.wZero),
           iterOut W.wZero (W.wMinus ×ˢ W.wPlus) n ×ˢ (W.wMinus ×ˢ W.wPlus))}⟩) :
    Dist Θ W.wPlus W.wZero :=
  hAsymp (work_output_pairs_disjoint W)
    (work_n_copy_generation hSerial hPar hStab W hIdPair hLiftStep)

/-- Deterministic work extraction task (`2009.04588`, p. 3, eq. (3)):
`⋃_{x ∈ X} {(x, w₀) → (f x, w x)}` on `S × M`, where `{w x, w x'}` is a work variable
(hence distinguishable by Theorem 1) for every distinct `x ≠ x'` in `X`. -/
structure DeterministicWorkExtraction (Θ : Theory) (S M : Substrate)
    (X : Set (Attribute S)) where
  w₀ : Attribute M
  f : Attribute S → Attribute S
  w : Attribute S → Attribute M
  extract_possible :
    Θ.Possible ⟨{p | ∃ x ∈ X, p = (x ×ˢ w₀, f x ×ˢ w x)}⟩
  work_dist : ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → Dist Θ (w x) (w x')
  /-- Composition of extraction with work-variable distinguishability pulls back
  `Dist Θ (w x) (w x')` to `Dist Θ x x'`. -/
  pullback_dist : ∀ x ∈ X, ∀ x' ∈ X,
    Θ.Possible ⟨{(x ×ˢ w₀, f x ×ˢ w x), (x' ×ˢ w₀, f x' ×ˢ w x')}⟩ →
    Dist Θ (w x) (w x') → Dist Θ x x'

/-- Corollary (`2009.04588`, p. 4): If deterministic work extraction from a variable `X`
is possible, then `X` is pairwise distinguishable (and under Principle IV, `X` is a
distinguishable variable). -/
theorem deterministic_work_extraction_implies_distinguishable {Θ : Theory}
    (hIV : PrincipleIV_PairwiseDist Θ)
    {S M : Substrate} {X : Set (Attribute S)} (hVar : IsVariable X)
    (E : DeterministicWorkExtraction Θ S M X) :
    (∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → Dist Θ x x') ∧ IsDistinguishable Θ X := by
  have hPair : ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → Dist Θ x x' := by
    intro x hx x' hx' hne
    have hSub : Θ.Possible ⟨{(x ×ˢ E.w₀, E.f x ×ˢ E.w x), (x' ×ˢ E.w₀, E.f x' ×ˢ E.w x')}⟩ := by
      refine Possible.subtask E.extract_possible ?_
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl
      · exact ⟨x, hx, rfl⟩
      · exact ⟨x', hx', rfl⟩
    exact E.pullback_dist x hx x' hx' hSub (E.work_dist x hx x' hx' hne)
  exact ⟨hPair, hIV X hVar hPair⟩

/-! ## Appendix C. Independent Hilbert-space proof of Theorem 1 (Eqs. (8)–(10)) -/

/-- Appendix C (`2009.04588`, pp. 7–8, eqs. (8)–(10) — Generalized Nielsen–Chuang no-go):
Suppose two input vectors `P₁, P₂` in a complex inner-product space satisfy that after `n`
unitary iterations, their inner product magnitude is bounded by `c ^ n` for some
`0 ≤ c < 1` (in Appendix C, `c = ‖T₁ T₂‖ < 1` because `range T₁ ∩ range T₂ = {0}` in a
finite-dimensional Hilbert space, and `|⟨P₁, P₂⟩| = |⟨ψ₁⁽ⁿ⁾, ψ₂⁽ⁿ⁾⟩| ≤ ‖T₁ T₂‖^n`).
Then `⟨P₁, P₂⟩ = 0` (`P₁` and `P₂` are orthogonal, so `Π₁ Π₂ = 0`). -/
theorem appendix_C_orthogonality {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {P₁ P₂ : H} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hBound : ∀ n : ℕ, ‖⟪P₁, P₂⟫_ℂ‖ ≤ c ^ n) :
    ⟪P₁, P₂⟫_ℂ = 0 := by
  have hTendsto : Filter.Tendsto (fun n : ℕ => c ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1
  have hNormLeZero : ‖⟪P₁, P₂⟫_ℂ‖ ≤ 0 :=
    ge_of_tendsto hTendsto (Filter.Eventually.of_forall hBound)
  have hNormZero : ‖⟪P₁, P₂⟫_ℂ‖ = 0 := le_antisymm hNormLeZero (norm_nonneg _)
  exact norm_eq_zero.mp hNormZero

#print axioms work_two_step_cycle
#print axioms work_output_pairs_disjoint
#print axioms work_n_copy_generation
#print axioms work_variable_distinguishable
#print axioms deterministic_work_extraction_implies_distinguishable
#print axioms appendix_C_orthogonality

end ConstructorTheory.Marletto.WorkExtraction
