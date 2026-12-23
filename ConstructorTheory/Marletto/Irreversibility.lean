/-
Copyright (c) 2026 ben. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ben
-/
module

public import ConstructorTheory.Marletto.Thermodynamics
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!
# Constructor-Based Irreversibility in Quantum Systems (Marletto et al., arXiv:2009.14649)

Formalization of Chiara Marletto, Vlatko Vedral, Laura Knoll, Fabrizio Piacentini,
Ettore Bernardi, Enrico Rebufello, Alessio Avella, Marco Gramegna, Ivo Pietro Degiovanni,
and Marco Genovese, *Emergence of Constructor-based Irreversibility in Quantum Systems:
Theory and Experiment*, Phys. Rev. Lett. 128 (2022), 080401 (`arXiv:2009.14649v2`).

## Contents
- §1, eqs. (1)–(2): `ConstructorBasedIrreversible` (`Θ.Possible T ∧ Θ.Impossible Tᵀ`),
  and compatibility with a time-reversal-symmetric underlying dynamics.
- §2, eqs. (3)–(7): Approximate-constructor error `ε`, `n`-use steadiness `S(n)`, and
  relative deterioration `δ(n) = ε / S(n)` (`ApproxConstructorMetrics`).
- §3, eqs. (8)–(11): Partial-swap quantum homogenizer single-use Bloch-vector recurrence
  (`homogenizerSingleUse`), exact closed form `β_N = c^(2N) β₀ + (1 - c^(2N)) α₀`
  (`homogenizer_single_use_closed_form`), and convergence `β_N → α₀` as `N → ∞`
  (`homogenizer_single_use_converges`, eq. (11)).
- **Mathematical audit of eqs. (7), (12), (13)** (`homogenizer_fixed_N_iterated_limit_diverges`):
  Under the paper's separable-rest scaling `S_N(n) = S_N(1)^n` with `0 < S_N(1) < 1` and
  `ε_N > 0`, for every fixed finite `N`, `δ_N(n) = ε_N / S_N(1)^n → ∞` as `n → ∞`.
  Hence the iterated limit `lim_{N→∞} lim_{n→∞} δ_N(n) = 0` stated in eq. (12) does not
  hold as written; the genuine mathematical asymmetry lies in the finite-`N` single-use /
  scaling rates (proved rigorously in `ConstructorTheory.Marletto.SzilardErasure`).
-/

@[expose] public section

namespace ConstructorTheory.Marletto.Irreversibility

open ConstructorTheory
open ConstructorTheory.Task
open ConstructorTheory.Theory
open ConstructorTheory.Marletto.Information

/-! ## §1. Constructor-based irreversibility (Eqs. (1)–(2)) -/

/-- Constructor-based irreversibility (`2009.14649`, pp. 1–2, eqs. (1)–(2)):
a task `T` is possible while its transpose `Tᵀ` is impossible. -/
def ConstructorBasedIrreversible (Θ : Theory) {S : Substrate} (T : Task S) : Prop :=
  Θ.Possible T ∧ Θ.Impossible Tᵀ

/-- §2 (`2009.14649`, pp. 2–3, eqs. (5)–(7)): Approximate-constructor performance metrics
for a family of `N`-qubit approximate constructors: single-use error `err N`, `n`-use
steadiness `steadiness N n`, and relative deterioration `relDet N n = err N / steadiness N n`. -/
structure ApproxConstructorMetrics where
  err : ℕ → ℝ
  steadiness : ℕ → ℕ → ℝ
  err_nonneg : ∀ N, 0 ≤ err N
  steadiness_pos : ∀ N n, 0 < steadiness N n

/-- Relative deterioration `δ(N, n) = ε_N / S_N(n)` (`2009.14649`, eq. (6)). -/
noncomputable def ApproxConstructorMetrics.relDet (M : ApproxConstructorMetrics) (N n : ℕ) : ℝ :=
  M.err N / M.steadiness N n

/-! ## §3. Quantum homogenizer single-use Bloch dynamics (Eqs. (8)–(11)) -/

/-- Single-use Bloch-vector update of a qubit passing sequentially through `N` reservoir
qubits initialized at Bloch coordinate `α₀`, with coupling parameter `p = cos² η`:
at each partial swap (eq. (8)), `β_{k+1} = p * β_k + (1 - p) * α₀`. -/
def homogenizerSingleUse (p α₀ β₀ : ℝ) : ℕ → ℝ
  | 0 => β₀
  | k + 1 => p * homogenizerSingleUse p α₀ β₀ k + (1 - p) * α₀

/-- Exact closed form for the `N`-qubit single-use homogenizer output:
`β_N = p^N * β₀ + (1 - p^N) * α₀`. -/
theorem homogenizer_single_use_closed_form (p α₀ β₀ : ℝ) (N : ℕ) :
    homogenizerSingleUse p α₀ β₀ N = p ^ N * β₀ + (1 - p ^ N) * α₀ := by
  induction N with
  | zero => simp [homogenizerSingleUse]
  | succ k ih =>
    simp only [homogenizerSingleUse, ih, pow_succ]
    ring

/-- Claim 1 (`2009.14649`, eq. (11)): For any coupling `η` with `0 ≤ cos² η < 1`
(e.g., `η ∈ (0, π/2)`), the single-use homogenizer output converges to the reservoir
state `α₀` as `N → ∞` for EVERY input `β₀` and target `α₀` (both pure→mixed and
mixed→pure satisfy Condition (i)). -/
theorem homogenizer_single_use_converges (p α₀ β₀ : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    Filter.Tendsto (homogenizerSingleUse p α₀ β₀) Filter.atTop (nhds α₀) := by
  have hfun : homogenizerSingleUse p α₀ β₀ = fun N => p ^ N * β₀ + (1 - p ^ N) * α₀ := by
    funext N
    exact homogenizer_single_use_closed_form p α₀ β₀ N
  rw [hfun]
  have hpow : Filter.Tendsto (fun N : ℕ => p ^ N) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hp0 hp1
  have h1 : Filter.Tendsto (fun N : ℕ => p ^ N * β₀) Filter.atTop (nhds (0 * β₀)) :=
    hpow.mul tendsto_const_nhds
  have h2 : Filter.Tendsto (fun N : ℕ => (1 - p ^ N) * α₀) Filter.atTop (nhds ((1 - 0) * α₀)) :=
    (tendsto_const_nhds.sub hpow).mul tendsto_const_nhds
  simpa using h1.add h2

/-! ## Mathematical audit of the iterated limit order in Eqs. (7), (12), (13) -/

/-- Audit of `2009.14649`, eqs. (7), (12), (13): Under the paper's separable-rest
approximation `S_N(n) = s^n` with `0 < s < 1` and strictly positive finite-`N` error
`ε > 0`, the relative deterioration `δ(n) = ε / s^n` diverges to `+∞` as `n → ∞` for
every fixed `N` (regardless of whether the task is pure→mixed or mixed→pure). -/
theorem homogenizer_fixed_N_iterated_limit_diverges
    {ε s : ℝ} (hε : 0 < ε) (hs0 : 0 < s) (hs1 : s < 1) :
    ∀ M : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, M < ε / s ^ n := by
  intro M
  have hpow : Filter.Tendsto (fun n : ℕ => s ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hs0) hs1
  -- Choose `δ > 0` small enough that `M < ε / δ` (e.g. `δ = ε / (max M 0 + 1)`):
  set B := max M 0 + 1
  have hBpos : 0 < B := by positivity
  have hδpos : 0 < ε / B := div_pos hε hBpos
  have hev := (Metric.tendsto_atTop.mp hpow) (ε / B) hδpos
  rcases hev with ⟨n₀, hn₀⟩
  refine ⟨n₀, fun n hn => ?_⟩
  have hdist := hn₀ n hn
  rw [Real.dist_eq, sub_zero, abs_of_pos (pow_pos hs0 n)] at hdist
  have hMB : M < B := by
    have : M ≤ max M 0 := le_max_left M 0
    linarith
  have hB_lt : B < ε / s ^ n := by
    rw [lt_div_iff₀ (pow_pos hs0 n)]
    have hmul : s ^ n * B < (ε / B) * B := mul_lt_mul_of_pos_right hdist hBpos
    have hsimp : (ε / B) * B = ε := div_mul_cancel₀ ε (ne_of_gt hBpos)
    linarith
  exact lt_trans hMB hB_lt

#print axioms homogenizer_single_use_closed_form
#print axioms homogenizer_single_use_converges
#print axioms homogenizer_fixed_N_iterated_limit_diverges

end ConstructorTheory.Marletto.Irreversibility
