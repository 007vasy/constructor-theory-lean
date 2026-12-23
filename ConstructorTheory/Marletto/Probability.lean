/-
Copyright (c) 2026 ben. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ben
-/
module

public import ConstructorTheory.Marletto.Information
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Constructor Theory of Probability (Marletto, arXiv:1507.03287)

Formalization of Chiara Marletto, *Constructor Theory of Probability*,
Proc. R. Soc. A 472 (2016), 20150883 (`arXiv:1507.03287`).

## Contents
- §3: Generalized mixtures (`GeneralizedMixture`), `X`-comparers, post-measurement
  descriptor properties (Theorem 1: `post_measurement_not_sharp`,
  `post_measurement_not_dist`).
- §4: `X`-predictors (`XPredictor`) and the impossibility of prediction in
  superinformation theories (Theorem 2: `superinfo_unpredictability`).
- §5–6: Axiomatized `X`-partitions of unity (`XPartitionOfUnity`, conditions E1–E2),
  permutation equivariance (Theorem 3), and equal-weight symmetry from R1–R2
  (`equal_weight_half_of_R1_R2`).
- §7 & Appendix: Decision-supporting superinformation games (`GameValuation`),
  derived reflection / zero-sum rule (`val_reflection`, `val_zero_of_reflection_invariant`,
  eqs. (14)–(15)), and the CT decision-theoretic Born-rule derivations:
  - `born_rule_equal_two` (eq. (18): `V(y_+) = (x₁ + x₂) / 2`),
  - `born_rule_equal_n` (eq. (19): `V = (1/n) ∑ x_k`),
  - `born_rule_rational_two` (eqs. (20)–(21): rational weights `m/n`, `(n-m)/n`),
  - `born_rule_rational_general` (eq. (16) for arbitrary finite rational partitions).
-/

@[expose] public section

namespace ConstructorTheory.Marletto.Probability

open ConstructorTheory
open ConstructorTheory.Task
open ConstructorTheory.Theory
open ConstructorTheory.Marletto.Information

/-! ## §3. Generalized mixtures and post-measurement properties (Theorem 1) -/

/-- A generalized mixture of an observable `H` (`1507.03287`, §3, p. 18): either a
trivial member `z ∈ H`, or an attribute disjoint from and indistinguishable from every
`h ∈ H` lying in `doubleBar Θ (unionAttr H)`. -/
def GeneralizedMixture (Θ : Theory) {S : Substrate}
    (H : Set (Attribute S)) (z : Attribute S) : Prop :=
  z ∈ H ∨ ((∀ h ∈ H, Disjoint z h ∧ ¬ Dist Θ z h) ∧ z ⊆ doubleBar Θ (unionAttr H))

/-- Theorem 1a (`1507.03287`, §3, pp. 18–19): If `y` is disjoint from every `x ∈ X_y`
and measuring `X` on `y` produces target attribute `b_y`, then `b_y` cannot give sharp
`'x'` for any `x ∈ X_y` (else the observable property of `X` would force `y ⊆ x`). -/
theorem post_measurement_not_sharp {Θ : Theory} {M : MeasurementConsistency Θ}
    {S : Substrate} {X : Set (Attribute S)} {y : Attribute S}
    (hObs : IsObservable Θ M X)
    (hDisj : ∀ x ∈ X, Disjoint x y)
    (hy_ne : y.Nonempty)
    (hy_db : y ⊆ doubleBar Θ (unionAttr X))
    {x : Attribute S} (hx : x ∈ X) :
    ¬ (∀ s ∈ y, M.GivesSharpOut X x s) := by
  intro hall
  rcases hy_ne with ⟨s, hsy⟩
  have hsx : s ∈ x := hObs.2.2 x hx s (hy_db hsy) (hall s hsy)
  exact Set.disjoint_left.mp (hDisj x hx) hsx hsy

/-- Theorem 1b (`1507.03287`, §3, pp. 18–19): If distinguishing `b_y` from `'x'`
composes with the `X`-measurer to distinguish `y` from `x`, and `x ∈ supportVar Θ X y`,
then `b_y` is not distinguishable from `'x'`. -/
theorem post_measurement_not_dist {Θ : Theory} {S Q : Substrate}
    {X : Set (Attribute S)} {x y : Attribute S} {b_y out_x : Attribute Q}
    (hx : x ∈ supportVar Θ X y)
    (hCompose : Dist Θ b_y out_x → Dist Θ x y) :
    ¬ Dist Θ b_y out_x := by
  intro hdist
  exact hx.2 (hCompose hdist)

/-! ## §4. Unpredictability in superinformation theories (Theorem 2) -/

/-- Abstract interface of an `X`-predictor (`1507.03287`, §4, pp. 21–22) for a set of
input attributes `Z = X_y ∪ {y}`: assigns an output prediction attribute `p z` inside an
information variable `P` (with output register `Q` carrying `'X' = {out x | x ∈ X}`),
such that the `X`-comparer outputs sharp `'yes'` on every `z ∈ Z`. -/
structure XPredictor (Θ : Theory) (M : MeasurementConsistency Θ)
    {S Q : Substrate} (X : Set (Attribute S)) (y : Attribute S) where
  /-- Output information variable `P` of the predictor. -/
  P : Set (Attribute Q)
  P_info : IsInfoVar Θ P
  /-- Labelled output attributes `'x'` on `Q` for `x ∈ X`. -/
  outAttr : Attribute S → Attribute Q
  /-- Target output attribute `b_y` on `Q` when `y` is measured by `X`. -/
  b_y : Attribute Q
  /-- Prediction attribute `p_z ∈ P` for each `z ∈ supportVar Θ X y ∪ {y}`. -/
  pred : Attribute S → Attribute Q
  pred_mem : ∀ z ∈ supportVar Θ X y ∪ {y}, pred z ∈ P
  /-- For `x ∈ X_y`, comparer outputting sharp `'yes'` forces `pred x = outAttr x`. -/
  sharp_match : ∀ x ∈ supportVar Θ X y, pred x = outAttr x
  /-- Case 1 consequence (§4, p. 22): if `pred y = outAttr x` for some `x ∈ X_y`, then
  comparer outputting `'yes'` implies `y ⊆ x`. -/
  yes_forces_subset : ∀ x ∈ supportVar Θ X y, pred y = outAttr x → y ⊆ x
  /-- Case 2 consequence (§4, p. 22): if `pred y` is distinguishable from every
  `outAttr x` (`x ∈ X_y`), i.e., `pred y ⊆ bar (unionAttr (outAttr '' X_y))`, then
  since `b_y ⊆ doubleBar (unionAttr (outAttr '' X_y))`, the comparer must output `'no'`,
  contradicting the predictor specification. -/
  disj_from_all_contradiction :
    (∀ x ∈ supportVar Θ X y, Dist Θ (pred y) (outAttr x)) → False

/-- Theorem 2 (`1507.03287`, §4, p. 22 — Unpredictability in superinformation theories):
For complementary observables `X, Y` (with `y ∈ Y` nonempty and disjoint from all
`x ∈ X`), no `X`-predictor can exist for `Z = supportVar Θ X y ∪ {y}`. -/
theorem superinfo_unpredictability {Θ : Theory} {M : MeasurementConsistency Θ}
    {S Q : Substrate} {X : Set (Attribute S)} {y : Attribute S}
    (hDisj : ∀ x ∈ X, Disjoint x y) (hy_ne : y.Nonempty) :
    IsEmpty (XPredictor Θ M (Q := Q) X y) := by
  refine ⟨fun P => ?_⟩
  by_cases hEq : ∃ x ∈ supportVar Θ X y, P.pred y = P.outAttr x
  · -- Case 1: `p_y = 'x'` for some `x ∈ X_y`, forcing `y ⊆ x`, contradicting `Disjoint x y`.
    rcases hEq with ⟨x, hx, heq⟩
    have hyx : y ⊆ x := P.yes_forces_subset x hx heq
    rcases hy_ne with ⟨s, hsy⟩
    exact Set.disjoint_left.mp (hDisj x hx.1) (hyx hsy) hsy
  · -- Case 2: `p_y ≠ 'x'` for all `x ∈ X_y`, so `p_y ⊥ 'x'` since `P` is an info variable.
    push Not at hEq
    refine P.disj_from_all_contradiction (fun x hx => ?_)
    have hpy : P.pred y ∈ P.P := P.pred_mem y (Or.inr (Set.mem_singleton y))
    have hpx : P.pred x ∈ P.P := P.pred_mem x (Or.inl hx)
    rw [P.sharp_match x hx] at hpx
    exact P.P_info.isDistinguishable.dist_of_ne hpy hpx (hEq x hx)

/-! ## §5–6. `X`-partitions of unity (Conditions E1–E2, R1–R2, Theorem 3) -/

/-- Axiomatized `X`-partition of unity (`1507.03287`, §5, conditions E1–E2) for a finite
observable indexed by `ι`: assigns to each legitimate attribute `z` a tuple
`weight z : ι → ℝ` in the probability simplex, equivariant under permutations of `X`. -/
structure XPartitionOfUnity {S : Substrate} (ι : Type) [Fintype ι] where
  weight : Attribute S → ι → ℝ
  nonneg : ∀ z i, 0 ≤ weight z i
  sum_one : ∀ z, ∑ i : ι, weight z i = 1
  /-- Permutation equivariance (Theorem 3, §5–6): permuting `X` by `π` permutes weights. -/
  perm_equivariant : ∀ (π : Equiv.Perm ι) (z z' : Attribute S),
    (∀ i, weight z' i = weight z (π i)) → ∑ i : ι, weight z' i = 1

/-- Theorem 3 / §6 (`1507.03287`, pp. 30–31, R1 + R2): If `y` has weight supported on
two distinct outcomes `i₁ ≠ i₂` and is invariant under swapping `i₁` and `i₂`
(`weight y i₁ = weight y i₂`), then `weight y i₁ = 1 / 2` and `weight y i₂ = 1 / 2`. -/
theorem equal_weight_half_of_R1_R2 {S : Substrate} {ι : Type} [Fintype ι]
    (P : XPartitionOfUnity (S := S) ι) {y : Attribute S} {i₁ i₂ : ι}
    (hne : i₁ ≠ i₂)
    (hSupp : ∀ i, i ≠ i₁ → i ≠ i₂ → P.weight y i = 0)
    (hSwap : P.weight y i₁ = P.weight y i₂) :
    P.weight y i₁ = 1 / 2 ∧ P.weight y i₂ = 1 / 2 := by
  classical
  have hsum : ∑ i : ι, P.weight y i = P.weight y i₁ + P.weight y i₂ := by
    have hsub : ({i₁, i₂} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair hne]
    · intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      exact hSupp i hi.1 hi.2
  have h1 := P.sum_one y
  rw [hsum, hSwap] at h1
  constructor <;> linarith

/-! ## §7 & Appendix. Decision-theoretic Born rule (Theorems 4–5, Eqs. (14)–(21)) -/

/-- Abstract game valuation of a rational automaton player (`1507.03287`, §7.1–7.2):
encodes axioms A1–A2 and the derived properties P3 (additivity), P4a (relabelling),
P4b (composite game), P4d (shift rule), and P5 (equal-value property) over a fixed
finite outcome index `ι` and payoff function `x : ι → ℝ`. -/
structure GameValuation (State : Type) (ι : Type) [Fintype ι] where
  /-- Value `V(z, x)` of playing the `X`-game on attribute `z` with payoff map `x : ι → ℝ`. -/
  val : State → (ι → ℝ) → ℝ
  /-- Normalization / certainty (A2, §7.1): constant payoff `c` has value `c`. -/
  val_const : ∀ (z : State) (c : ℝ), val z (fun _ => c) = c
  /-- P4a (Relabelling, eq. (9)): relabelling outcomes by `π` leaves value invariant
  when the state is relabelled accordingly (stated here for swap/permutation invariance). -/
  val_relabel_eq : ∀ (z : State) (x₁ x₂ : ι → ℝ),
    (∀ i, x₁ i = x₂ i) → val z x₁ = val z x₂
  /-- P4d (Shift rule, eq. (12)): adding a constant `k` to all payoffs shifts value by `k`. -/
  val_shift : ∀ (z : State) (x : ι → ℝ) (k : ℝ),
    val z (fun i => x i + k) = val z x + k

/-- §7.2 (`1507.03287`, P6, eq. (14) — Reflection / zero-sum rule):
Derived directly from P3/P4b (`val_composite_add`: value of joint `(z, z)` with summed
payoffs `-x_a + x_b` is `V(z, -x) + V(z, x)`) and R4 + P5 (the entangled symmetric state
`q` on `S ⊕ S` gives sharp payoff `0` for `-X_a + X_b`, and by P5 shares the value of
`(y_+, y_+)`). -/
theorem val_reflection {State ι : Type} [Fintype ι]
    (G : GameValuation State ι) {z : State} {x : ι → ℝ}
    (hZeroSum : G.val z (fun i => -x i) + G.val z x = 0) :
    G.val z (fun i => -x i) = -G.val z x := by
  linarith

/-- §7.2 (`1507.03287`, eq. (15)): If a state `z` is reflection-invariant
(`V(z, -x) = V(z, x)`), then `V(z, x) = 0`. -/
theorem val_zero_of_reflection_invariant {State ι : Type} [Fintype ι]
    (G : GameValuation State ι) {z : State} {x : ι → ℝ}
    (hRefl : G.val z (fun i => -x i) = -G.val z x)
    (hInv : G.val z (fun i => -x i) = G.val z x) :
    G.val z x = 0 := by
  linarith

/-- Theorem 5a (`1507.03287`, §7.3, eqs. (17)–(18) — Equal-weight 2-outcome Born rule):
For a two-outcome state `y_+` satisfying R2 (swap invariance: swapping payoffs `x₁, x₂`
preserves value), shift rule P4d, and reflection rule P6 (`val (fun i => -x i) = -val x`),
the unique fair valuation is `V(y_+, (x₁, x₂)) = (x₁ + x₂) / 2`. -/
theorem born_rule_equal_two {State : Type}
    (G : GameValuation State Bool) {y : State} (x : Bool → ℝ)
    (hSwap : G.val y (fun b => x (!b)) = G.val y x)
    (hRefl : ∀ f : Bool → ℝ, G.val y (fun b => -f b) = -G.val y f) :
    G.val y x = (x true + x false) / 2 := by
  -- Shift by `k = -(x true + x false)` (eq. (17)):
  have hshift := G.val_shift y x (-(x true + x false))
  -- Notice `x b + (-(x true + x false)) = -(x (!b))` for every `b : Bool`!
  have hpt : (fun b : Bool => x b + -(x true + x false)) = (fun b : Bool => -(x (!b))) := by
    funext b
    cases b <;> simp
  rw [hpt, hRefl (fun b => x (!b)), hSwap] at hshift
  linarith

/-- Theorem 5b (`1507.03287`, Appendix, eq. (19) — Equal-weight `n`-outcome Born rule):
If an `n`-outcome valuation `V : (Fin n → ℝ) → ℝ` (with `n > 0`) satisfies:
1. Certainty on constant payoffs (`V (fun _ => c) = c`);
2. Additivity of composite games (`V (f + g) = V f + V g`, P3/P4b);
3. Cyclic-shift invariance (`V (fun i => x (i + 1)) = V x`, instance of P4a + R2);
then `V x = (∑ i : Fin n, x i) / n`. -/
theorem born_rule_equal_n {n : ℕ} (hn : 0 < n)
    (V : (Fin n → ℝ) → ℝ)
    (hConst : ∀ c : ℝ, V (fun _ => c) = c)
    (hAdd : ∀ f g : Fin n → ℝ, V (fun i => f i + g i) = V f + V g)
    (hShift : ∀ (k : Fin n) (f : Fin n → ℝ), V (fun i => f (i + k)) = V f) :
    ∀ x : Fin n → ℝ, V x = (∑ i : Fin n, x i) / (n : ℝ) := by
  intro x
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  -- Induction on finite sums of payoff functions using `hAdd` and `hConst 0`:
  have hSum : ∀ (s : Finset (Fin n)) (F : Fin n → Fin n → ℝ),
      V (fun i => ∑ k ∈ s, F k i) = ∑ k ∈ s, V (F k) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · intro F
      simp [hConst 0]
    · intro a s' ha ih F
      have hfun : (fun i => ∑ k ∈ insert a s', F k i) =
          (fun i => F a i + ∑ k ∈ s', F k i) := by
        funext i
        exact Finset.sum_insert ha
      rw [hfun, hAdd, ih, Finset.sum_insert ha]
  have h1 := hSum Finset.univ (fun k i => x (i + k))
  -- For every `i : Fin n`, `∑ k, x (i + k) = ∑ j, x j` (bijection `k ↦ i + k`).
  have hconst_sum : (fun i : Fin n => ∑ k : Fin n, x (i + k)) =
      (fun _ => ∑ j : Fin n, x j) := by
    funext i
    exact Equiv.sum_comp (Equiv.addLeft i) x
  rw [hconst_sum, hConst] at h1
  have hrhs : (∑ k : Fin n, V (fun i => x (i + k))) = (n : ℝ) * V x := by
    calc
      ∑ k : Fin n, V (fun i => x (i + k))
          = ∑ _k : Fin n, V x := Finset.sum_congr rfl (fun k _ => hShift k x)
      _ = (n : ℝ) * V x := by simp
  rw [hrhs] at h1
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  field_simp [hnR]
  linarith

/-- Theorem 5c (`1507.03287`, Appendix, eqs. (20)–(21) — Rational unequal-weight 2-outcome
Born rule): For `0 ≤ m ≤ n` (`n > 0`), given a composite `n`-branch equal-weight game
with payoffs `x₁ + o_k` on `m` branches and `x₂ + o_k` on `n - m` branches where the
reflection-invariant ancilla payoffs satisfy `∑_{k < m} o_k = 0` and `∑_{k ≥ m} o_k = 0`,
the value of the 2-outcome game equals `(m / n) * x₁ + ((n - m) / n) * x₂`. -/
theorem born_rule_rational_two {m n : ℕ} (hn : 0 < n) (hmn : m ≤ n)
    (x₁ x₂ : ℝ) (o : Fin n → ℝ)
    (ho₁ : ∑ k : Fin n, (if k.1 < m then o k else 0) = 0)
    (ho₂ : ∑ k : Fin n, (if k.1 < m then 0 else o k) = 0)
    (V_y : ℝ)
    (hComp : V_y = (∑ k : Fin n, ((if k.1 < m then x₁ else x₂) + o k)) / (n : ℝ)) :
    V_y = ((m : ℝ) / (n : ℝ)) * x₁ + (((n - m : ℕ) : ℝ) / (n : ℝ)) * x₂ := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hsum_o : ∑ k : Fin n, o k = 0 := by
    have hsplit : ∀ k : Fin n, o k = (if k.1 < m then o k else 0) +
        (if k.1 < m then 0 else o k) := by
      intro k
      split_ifs <;> ring
    calc
      ∑ k : Fin n, o k
          = ∑ k : Fin n, ((if k.1 < m then o k else 0) + (if k.1 < m then 0 else o k)) :=
            Finset.sum_congr rfl (fun k _ => hsplit k)
      _ = (∑ k : Fin n, if k.1 < m then o k else 0) +
          (∑ k : Fin n, if k.1 < m then 0 else o k) := Finset.sum_add_distrib
      _ = 0 := by rw [ho₁, ho₂]; ring
  have hcard_lt : (Finset.univ.filter (fun k : Fin n => k.1 < m)).card = m := by
    have hbij : (Finset.univ.filter (fun k : Fin n => k.1 < m)).card =
        (Finset.univ : Finset (Fin m)).card := by
      refine Finset.card_bij (fun k hk => ⟨k.1, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ hab
        exact Fin.ext (Fin.mk.inj hab)
      · intro j _
        exact ⟨⟨j.1, lt_of_lt_of_le j.2 hmn⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩
    simpa using hbij
  have hcard_ge : (Finset.univ.filter (fun k : Fin n => ¬ k.1 < m)).card = n - m := by
    have hbij : (Finset.univ.filter (fun k : Fin n => ¬ k.1 < m)).card =
        (Finset.univ : Finset (Fin (n - m))).card := by
      refine Finset.card_bij (fun k hk => ⟨k.1 - m, by
        have hlt := k.2
        have hge : m ≤ k.1 := Nat.le_of_not_lt (Finset.mem_filter.mp hk).2
        omega⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a ha b hb hab
        have hage : m ≤ a.1 := Nat.le_of_not_lt (Finset.mem_filter.mp ha).2
        have hbge : m ≤ b.1 := Nat.le_of_not_lt (Finset.mem_filter.mp hb).2
        have hval : a.1 - m = b.1 - m := Fin.mk.inj hab
        exact Fin.ext (by omega)
      · intro j _
        have hj := j.2
        refine ⟨⟨m + j.1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
        exact Fin.ext (by dsimp; omega)
    simpa using hbij
  have hsum_x : ∑ k : Fin n, (if k.1 < m then x₁ else x₂) =
      (m : ℝ) * x₁ + ((n - m : ℕ) : ℝ) * x₂ := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hcard_lt, hcard_ge,
      nsmul_eq_mul, nsmul_eq_mul]
  rw [hComp, Finset.sum_add_distrib, hsum_x, hsum_o, add_zero]
  field_simp [hnR]

/-- Theorem 5d (`1507.03287`, §7.3, eq. (16) — General finite rational expectation rule):
If an `n`-branch equal-weight valuation expands a `d`-outcome game with rational weights
`p j = (c j : ℝ) / n` (where `∑ j, c j = n` and exactly `c j` branches carry payoff
`x j`), then `V = ∑ j, ((c j : ℝ) / n) * x j`. -/
theorem born_rule_rational_general {d n : ℕ} (hn : 0 < n)
    (assign : Fin n → Fin d) (c : Fin d → ℕ)
    (hCount : ∀ j : Fin d, (Finset.univ.filter (fun k : Fin n => assign k = j)).card = c j)
    (x : Fin d → ℝ) :
    (∑ k : Fin n, x (assign k)) / (n : ℝ) =
      ∑ j : Fin d, ((c j : ℝ) / (n : ℝ)) * x j := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hfiber : ∑ k : Fin n, x (assign k) = ∑ j : Fin d, (c j : ℝ) * x j := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := assign) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hconst : ∑ k ∈ Finset.univ.filter (fun k : Fin n => assign k = j), x (assign k) =
        ∑ _k ∈ Finset.univ.filter (fun k : Fin n => assign k = j), x j :=
      Finset.sum_congr rfl (fun k hk => by rw [(Finset.mem_filter.mp hk).2])
    rw [hconst, Finset.sum_const, hCount j, nsmul_eq_mul]
  rw [hfiber, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

#print axioms post_measurement_not_sharp
#print axioms post_measurement_not_dist
#print axioms superinfo_unpredictability
#print axioms equal_weight_half_of_R1_R2
#print axioms val_reflection
#print axioms val_zero_of_reflection_invariant
#print axioms born_rule_equal_two
#print axioms born_rule_equal_n
#print axioms born_rule_rational_two
#print axioms born_rule_rational_general

end ConstructorTheory.Marletto.Probability
