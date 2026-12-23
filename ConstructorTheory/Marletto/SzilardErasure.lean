/-
Copyright (c) 2026 ben. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ben
-/
module

public import ConstructorTheory.Marletto.Irreversibility
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# The Irreversibility Cost of Purifying Szilard's Engine (Violaris & Marletto, arXiv:2205.11310)

Formalization of Maria Violaris and Chiara Marletto, *The irreversibility cost of
purifying Szilard's engine: Is it possible to perform erasure using the quantum
homogenizer?*, New J. Phys. 24 (2022), 113030 (`arXiv:2205.11310v1`).

## Contents
- §1.2, eqs. (2)–(5): Exact `n`-use quantum constructor sets `Σ_T^(1)`, `Σ_T^(n)`, and
  `Σ_{C_T} = ⋂_n Σ_T^(n)` (`ExactConstructorModel`), with proofs of antitonicity
  (`sigmaN_antitone`) and convexity (Lemma 1: `sigmaOne_convex`, `sigmaN_convex`,
  `sigmaPerf_convex`).
- §1.2.2, Theorem 2 (`cnot_unitary_constructor_irreversibility`): Explicit 2-qubit CNOT
  `4×4` unitary witness proving that unitary reversibility (`U, U†` both unitary) does NOT
  imply constructor reversibility: `I/2 ∈ Σ_{C_T}(CNOT)` for `T = {|0⟩⟨0| → I/2}` while
  `Σ_{Tᵀ}^(1)(CNOT†) = ∅` for `Tᵀ = {I/2 → |0⟩⟨0|}` (for every trace-1 `2×2` state `ρ_C`).
- Appendix A–B, eqs. (18)–(33): Exact coupled Bloch-vector recurrences for the quantum
  homogenizer (`alphaPM`, `betaPM`, `alphaMP`, `betaMP`) and exact duality symmetries
  proved by induction:
  - `bloch_duality_sum_one` (eq. (33): `α_b^a + β_a^b = 1`)
  - `bloch_duality_swap` (eq. (29): `α_b^a = β̃_a^b` and `α̃_b^a = β_a^b`)
- Appendix C, eqs. (35)–(47): Exact single-use (`n = 1`) closed forms and strict
  finite-`N` irreversibility asymmetry (`erasure_single_use_asymmetry`): for every `N ≥ 1`
  and coupling `p = cos² η ∈ (0, 1)`, pure→mixed has strictly lower error (`ε_N^1 < ε̃_N^1`),
  strictly higher robustness (`δ_N^1 > δ̃_N^1`), and strictly lower relative deterioration
  (`R_N^1 < R̃_N^1`) than mixed→pure erasure.
- Honest audit of eq. (11) (`erasure_diagonal_duality`): `α_N^N + β_N^N = 1` and
  `β̃_N^N = α_N^N`, documenting why the diagonal limit `n = N → ∞` at fixed `η` does not
  drive `R_N^N → 0`.
-/

@[expose] public section

namespace ConstructorTheory.Marletto.SzilardErasure

open Matrix
open ConstructorTheory.Marletto.Irreversibility

/-! ## §1.2. Exact quantum constructor sets and convexity (Lemma 1, Eqs. (2)–(5)) -/

/-- Abstract linear quantum-channel model of a constructor `C` interacting with a substrate
`S` (`2205.11310`, §1.2, eqs. (2)–(5)):
- `outS` is the linear map `ρ_C ↦ tr_C(U (ρ_C ⊗ ρ_x) U†)` (reduced substrate output),
- `outC` is the linear map `ρ_C ↦ tr_S(U (ρ_C ⊗ ρ_x) U†)` (reduced constructor output). -/
structure ExactConstructorModel (M_C M_S : Type)
    [AddCommGroup M_C] [Module ℝ M_C] [AddCommGroup M_S] [Module ℝ M_S] where
  outS : M_C →ₗ[ℝ] M_S
  outC : M_C →ₗ[ℝ] M_C
  target : M_S

/-- `n`-use exact constructor set `Σ_T^(n)` (`2205.11310`, §1.2, eqs. (2) & (4)).
Indexed by `0`-based `k` so `sigmaN M 0 = Σ_T^(1)` and `sigmaN M k = Σ_T^(k+1)`. -/
def sigmaN {M_C M_S : Type}
    [AddCommGroup M_C] [Module ℝ M_C] [AddCommGroup M_S] [Module ℝ M_S]
    (M : ExactConstructorModel M_C M_S) : ℕ → Set M_C
  | 0 => {ρ | M.outS ρ = M.target}
  | k + 1 => {ρ | M.outS ρ = M.target ∧ M.outC ρ ∈ sigmaN M k}

/-- Perfect constructor set `Σ_{C_T} = ⋂_k Σ_T^(k+1)` (`2205.11310`, §1.2, eq. (5)). -/
def sigmaPerf {M_C M_S : Type}
    [AddCommGroup M_C] [Module ℝ M_C] [AddCommGroup M_S] [Module ℝ M_S]
    (M : ExactConstructorModel M_C M_S) : Set M_C :=
  ⋂ k : ℕ, sigmaN M k

/-- `Σ_T^(n)` is nested: `Σ_T^(k+2) ⊆ Σ_T^(k+1)`. -/
theorem sigmaN_antitone {M_C M_S : Type}
    [AddCommGroup M_C] [Module ℝ M_C] [AddCommGroup M_S] [Module ℝ M_S]
    (M : ExactConstructorModel M_C M_S) :
    ∀ k : ℕ, sigmaN M (k + 1) ⊆ sigmaN M k := by
  intro k
  induction k with
  | zero =>
    intro ρ hρ
    exact hρ.1
  | succ m ih =>
    intro ρ hρ
    exact ⟨hρ.1, ih hρ.2⟩

/-- Explicit convexity predicate on a real vector space (for `a, b ≥ 0, a + b = 1`). -/
def IsConvexSet {V : Type} [AddCommGroup V] [Module ℝ V] (S : Set V) : Prop :=
  ∀ {x y : V}, x ∈ S → y ∈ S → ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 →
    a • x + b • y ∈ S

/-- Lemma 1 (`2205.11310`, §1.2, eq. (3)): Every `n`-use exact constructor set `Σ_T^(n)`
is convex. -/
theorem sigmaN_convex {M_C M_S : Type}
    [AddCommGroup M_C] [Module ℝ M_C] [AddCommGroup M_S] [Module ℝ M_S]
    (M : ExactConstructorModel M_C M_S) (k : ℕ) :
    IsConvexSet (sigmaN M k) := by
  induction k with
  | zero =>
    intro x y hx hy a b _ _ hab
    change M.outS (a • x + b • y) = M.target
    rw [map_add, map_smul, map_smul, hx, hy, ← add_smul, hab, one_smul]
  | succ m ih =>
    intro x y hx hy a b ha hb hab
    refine ⟨?_, ?_⟩
    · rw [map_add, map_smul, map_smul, hx.1, hy.1, ← add_smul, hab, one_smul]
    · rw [map_add, map_smul, map_smul]
      exact ih hx.2 hy.2 ha hb hab

/-- Corollary to Lemma 1 (`2205.11310`, §1.2, eq. (5)): The perfect constructor set
`Σ_{C_T} = ⋂_k Σ_T^(k+1)` is convex. -/
theorem sigmaPerf_convex {M_C M_S : Type}
    [AddCommGroup M_C] [Module ℝ M_C] [AddCommGroup M_S] [Module ℝ M_S]
    (M : ExactConstructorModel M_C M_S) :
    IsConvexSet (sigmaPerf M) := by
  intro x y hx hy a b ha hb hab
  rw [sigmaPerf, Set.mem_iInter] at hx hy ⊢
  intro k
  exact sigmaN_convex M k (hx k) (hy k) ha hb hab

/-! ## §1.2.2. Theorem 2: Unitary reversibility ≠ constructor reversibility (CNOT witness) -/

/-- Explicit 2-qubit CNOT `4×4` matrix on basis `|00⟩, |01⟩, |10⟩, |11⟩`
(control = constructor `C`, target = substrate `S`). -/
def cnotMat : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, 0, 1;
     0, 0, 1, 0]

/-- `cnotMat` is Hermitian (`cnotMatᴴ = cnotMat`). -/
theorem cnotMat_conjTranspose : cnotMatᴴ = cnotMat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cnotMat, Matrix.conjTranspose]

/-- `cnotMat` is unitary (`cnotMat * cnotMatᴴ = 1`). -/
theorem cnotMat_unitary : cnotMat * cnotMatᴴ = 1 := by
  rw [cnotMat_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cnotMat, Matrix.mul_apply, Fin.sum_univ_four]

/-- Tensor product of two `2×2` matrices into a `4×4` matrix indexed by `Fin 4`
via `(i / 2, i % 2)`. -/
def kron2 (A B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j => A ⟨i.1 / 2, by omega⟩ ⟨j.1 / 2, by omega⟩ *
             B ⟨i.1 % 2, by omega⟩ ⟨j.1 % 2, by omega⟩

/-- Partial trace over the first qubit `C` (leaving substrate `S`):
`(trC M)_{s₁, s₂} = M_{s₁, s₂} + M_{2 + s₁, 2 + s₂}`. -/
def trC (M : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun s₁ s₂ =>
    M ⟨s₁.1, by omega⟩ ⟨s₂.1, by omega⟩ +
    M ⟨2 + s₁.1, by omega⟩ ⟨2 + s₂.1, by omega⟩

/-- Partial trace over the second qubit `S` (leaving constructor `C`):
`(trS M)_{c₁, c₂} = M_{2*c₁, 2*c₂} + M_{2*c₁ + 1, 2*c₂ + 1}`. -/
def trS (M : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun c₁ c₂ =>
    M ⟨2 * c₁.1, by omega⟩ ⟨2 * c₂.1, by omega⟩ +
    M ⟨2 * c₁.1 + 1, by omega⟩ ⟨2 * c₂.1 + 1, by omega⟩

/-- Pure state `|0⟩⟨0|` on one qubit. -/
def pureZero : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]

/-- Maximally mixed state `I/2` on one qubit. -/
noncomputable def maxMixed : Matrix (Fin 2) (Fin 2) ℂ := !![(1 / 2 : ℂ), 0; 0, (1 / 2 : ℂ)]

/-- Theorem 2 (`2205.11310`, §1.2.2, pp. 4–5): Unitary reversibility does NOT imply
constructor reversibility. Under `U = U† = CNOT`:
1. For `T = {|0⟩⟨0| → I/2}`, `ρ_C = I/2` is an exact, infinitely reusable constructor
   (both marginals of `U (I/2 ⊗ |0⟩⟨0|) U†` equal `I/2`, so `I/2 ∈ Σ_{C_T}(U)`).
2. For the transpose `Tᵀ = {I/2 → |0⟩⟨0|}` under `U† = CNOT`, NO trace-1 state `ρ_C` can
   perform `Tᵀ` even once (`tr_C(U† (ρ_C ⊗ I/2) U) = I/2 ≠ |0⟩⟨0|`, so `Σ_{Tᵀ}^(1)(U†) = ∅`). -/
theorem cnot_unitary_constructor_irreversibility :
    (trC (cnotMat * kron2 maxMixed pureZero * cnotMatᴴ) = maxMixed ∧
     trS (cnotMat * kron2 maxMixed pureZero * cnotMatᴴ) = maxMixed) ∧
    (∀ ρC : Matrix (Fin 2) (Fin 2) ℂ, ρC 0 0 + ρC 1 1 = 1 →
      trC (cnotMatᴴ * kron2 ρC maxMixed * cnotMat) ≠ pureZero) := by
  rw [cnotMat_conjTranspose]
  constructor
  · constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [trC, cnotMat, kron2, maxMixed, pureZero, Matrix.mul_apply, Matrix.vecMul,
          dotProduct, Fin.sum_univ_four]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [trS, cnotMat, kron2, maxMixed, pureZero, Matrix.mul_apply, Matrix.vecMul,
          dotProduct, Fin.sum_univ_four]
  · intro ρC htr heq
    have h11 := congrFun (congrFun heq 1) 1
    simp only [trC, cnotMat, maxMixed, pureZero, Matrix.mul_apply, Fin.sum_univ_four] at h11
    norm_num [kron2, Matrix.vecMul, dotProduct, Fin.sum_univ_four] at h11
    have hsimp : (ρC 0 0 + ρC 1 1) * (2 : ℂ)⁻¹ = 0 := by
      linear_combination h11
    rw [htr, one_mul] at hsimp
    norm_num at hsimp

/-! ## Appendix A–B. Exact Bloch-vector homogenizer recurrences & duality symmetries -/

/-- Exact coupled Bloch-vector recurrences for the **pure-to-mixed** homogenizer
(`2205.11310`, App. A, eqs. (18)–(25)), parameterized by `p = cos² η` (so `1 - p = sin² η`):
- Boundary: `α_j^0 = 0`, `β_0^n = 1` (for `n ≥ 1`),
- Step: `α_j^n = (1 - p) * β_{j-1}^n + p * α_j^{n-1}`,
        `β_j^n = p * β_{j-1}^n + (1 - p) * α_j^{n-1}`.
Implemented as a joint pair `(α_j^n, β_j^n)` by recursion on `n` and `j`. -/
def blochPM (p : ℝ) : ℕ → ℕ → ℝ × ℝ
  | 0, _ => (0, 1)
  | _ + 1, 0 => (0, 1)
  | n + 1, j + 1 =>
    let bPrev := (blochPM p (n + 1) j).2
    let aPrev := (blochPM p n (j + 1)).1
    ((1 - p) * bPrev + p * aPrev, p * bPrev + (1 - p) * aPrev)

/-- Pure-to-mixed reservoir Bloch coordinate `α_j^n`. -/
def alphaPM (p : ℝ) (j n : ℕ) : ℝ := (blochPM p n j).1

/-- Pure-to-mixed system Bloch coordinate `β_j^n`. -/
def betaPM (p : ℝ) (j n : ℕ) : ℝ := (blochPM p n j).2

/-- Exact coupled Bloch-vector recurrences for the **mixed-to-pure** homogenizer
(`2205.11310`, App. A, eqs. (26)–(27)):
- Boundary: `α̃_j^0 = 1`, `β̃_0^n = 0` (for `n ≥ 1`),
- Step: `α̃_j^n = (1 - p) * β̃_{j-1}^n + p * α̃_j^{n-1}`,
        `β̃_j^n = p * β̃_{j-1}^n + (1 - p) * α̃_j^{n-1}`. -/
def blochMP (p : ℝ) : ℕ → ℕ → ℝ × ℝ
  | 0, _ => (1, 0)
  | _ + 1, 0 => (1, 0)
  | n + 1, j + 1 =>
    let bPrev := (blochMP p (n + 1) j).2
    let aPrev := (blochMP p n (j + 1)).1
    ((1 - p) * bPrev + p * aPrev, p * bPrev + (1 - p) * aPrev)

/-- Mixed-to-pure reservoir Bloch coordinate `α̃_j^n`. -/
def alphaMP (p : ℝ) (j n : ℕ) : ℝ := (blochMP p n j).1

/-- Mixed-to-pure system Bloch coordinate `β̃_j^n`. -/
def betaMP (p : ℝ) (j n : ℕ) : ℝ := (blochMP p n j).2

/-- Exact complementarity between pure-to-mixed and mixed-to-pure (`α̃_j^n = 1 - α_j^n` and
`β̃_j^n = 1 - β_j^n`, since the recurrence is affine and preserves constant `1`). -/
theorem blochMP_eq_one_sub_blochPM (p : ℝ) :
    ∀ n j : ℕ, alphaMP p j n = 1 - alphaPM p j n ∧ betaMP p j n = 1 - betaPM p j n := by
  intro n
  induction n with
  | zero =>
    intro j
    simp [alphaMP, betaMP, alphaPM, betaPM, blochMP, blochPM]
  | succ k ih =>
    intro j
    induction j with
    | zero =>
      simp [alphaMP, betaMP, alphaPM, betaPM, blochMP, blochPM]
    | succ m ihm =>
      have h1 := ihm.2
      have h2 := (ih (m + 1)).1
      simp only [alphaMP, betaMP, alphaPM, betaPM, blochMP, blochPM] at h1 h2 ⊢
      rw [h1, h2]
      constructor <;> ring

/-- Proposition 5a (`2205.11310`, App. B, eq. (33)): Exact Bloch duality identity
`α_b^a + β_a^b = 1` for all `a, b : ℕ` (proved by strong induction on `a + b`). -/
theorem bloch_duality_sum_one (p : ℝ) :
    ∀ a b : ℕ, alphaPM p b a + betaPM p a b = 1 := by
  have hMain : ∀ s : ℕ, ∀ a b : ℕ, a + b = s → alphaPM p b a + betaPM p a b = 1 := by
    intro s
    induction s with
    | zero =>
      intro a b hab
      obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := ⟨by omega, by omega⟩
      simp [alphaPM, betaPM, blochPM]
    | succ s ih =>
      intro a b hab
      cases a with
      | zero =>
        cases b <;> simp [alphaPM, betaPM, blochPM]
      | succ m =>
        cases b with
        | zero =>
          simp [alphaPM, betaPM, blochPM]
        | succ k =>
          have h1 : alphaPM p (k + 1) m + betaPM p m (k + 1) = 1 := ih m (k + 1) (by omega)
          have h2 : alphaPM p (m + 1) k + betaPM p k (m + 1) = 1 := ih k (m + 1) (by omega)
          simp only [alphaPM, betaPM, blochPM] at h1 h2 ⊢
          linear_combination p * h1 + (1 - p) * h2
  exact fun a b => hMain (a + b) a b rfl

/-- Proposition 5b (`2205.11310`, App. B, eq. (29)): Exact swap duality between
pure-to-mixed and mixed-to-pure homogenizers: `α_b^a = β̃_a^b` and `α̃_b^a = β_a^b`. -/
theorem bloch_duality_swap (p : ℝ) (a b : ℕ) :
    alphaPM p b a = betaMP p a b ∧ alphaMP p b a = betaPM p a b := by
  have hsum := bloch_duality_sum_one p a b
  have hcomp1 := (blochMP_eq_one_sub_blochPM p b a).2
  have hcomp2 := (blochMP_eq_one_sub_blochPM p a b).1
  constructor <;> linarith

/-- Audit of `2205.11310`, eq. (11): On the diagonal `n = N`, exact duality enforces
`α_N^N + β_N^N = 1` and `β̃_N^N = α_N^N` (for all `N` and all couplings `p`). -/
theorem erasure_diagonal_duality (p : ℝ) (N : ℕ) :
    alphaPM p N N + betaPM p N N = 1 ∧ betaMP p N N = alphaPM p N N :=
  ⟨bloch_duality_sum_one p N N, (bloch_duality_swap p N N).1.symm⟩

/-! ## Appendix C. Exact single-use (`n = 1`) closed forms & strict irreversibility asymmetry -/

/-- Exact single-use (`n = 1`) closed forms for pure-to-mixed:
`β_N^1 = p^N` and (for `j ≥ 1`) `α_j^1 = (1 - p) * p^(j - 1)`. -/
theorem blochPM_single_use (p : ℝ) :
    (∀ N : ℕ, betaPM p N 1 = p ^ N) ∧
    (∀ k : ℕ, alphaPM p (k + 1) 1 = (1 - p) * p ^ k) := by
  have hβ : ∀ N : ℕ, betaPM p N 1 = p ^ N := by
    intro N
    induction N with
    | zero => simp [betaPM, blochPM]
    | succ k ih =>
      simp only [betaPM, blochPM] at ih ⊢
      rw [ih]
      ring
  refine ⟨hβ, fun k => ?_⟩
  have hk := hβ k
  simp only [alphaPM, betaPM, blochPM] at hk ⊢
  rw [hk]
  ring

/-- Elementary fidelity-geometry inequality driving the homogenizer irreversibility
asymmetry (`2205.11310`, App. C, eqs. (39)–(47)): for `0 < x < 1`,
`1 - x < √(1 - x²)` (quadratic vs. linear fidelity loss around pure vs. mixed states). -/
theorem one_sub_lt_sqrt_one_sub_sq {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    1 - x < Real.sqrt (1 - x ^ 2) := by
  have hpos : 0 < 1 - x := by linarith
  have hsq : (1 - x) ^ 2 < 1 - x ^ 2 := by nlinarith
  calc
    1 - x = Real.sqrt ((1 - x) ^ 2) := (Real.sqrt_sq (le_of_lt hpos)).symm
    _ < Real.sqrt (1 - x ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq

/-- Single-use pure-to-mixed error `ε_N^1 = (1 - √(1 - (β_N^1)²)) / 2` (App. C, eq. (39)). -/
noncomputable def errPM1 (p : ℝ) (N : ℕ) : ℝ :=
  (1 - Real.sqrt (1 - (betaPM p N 1) ^ 2)) / 2

/-- Single-use mixed-to-pure error `ε̃_N^1 = (1 - β̃_N^1) / 2` (App. C, eq. (40)). -/
noncomputable def errMP1 (p : ℝ) (N : ℕ) : ℝ :=
  (1 - betaMP p N 1) / 2

/-- Single-use pure-to-mixed robustness `δ_N^1 = ∏_{k < N} (1 + √(1 - (α_{k+1}^1)²)) / 2`
(App. C, eq. (44)). -/
noncomputable def robPM1 (p : ℝ) (N : ℕ) : ℝ :=
  ∏ k : Fin N, (1 + Real.sqrt (1 - (alphaPM p (k.1 + 1) 1) ^ 2)) / 2

/-- Single-use mixed-to-pure robustness `δ̃_N^1 = ∏_{k < N} (1 + α̃_{k+1}^1) / 2`
(App. C, eq. (45)). -/
noncomputable def robMP1 (p : ℝ) (N : ℕ) : ℝ :=
  ∏ k : Fin N, (1 + alphaMP p (k.1 + 1) 1) / 2

/-- Theorem (`2205.11310`, App. C, Table 1, eqs. (39)–(47) — Exact finite-`N` irreversibility
asymmetry of erasure using the quantum homogenizer):
For EVERY `N ≥ 1` and EVERY non-trivial coupling `p = cos² η ∈ (0, 1)`:
1. Pure-to-mixed error is strictly smaller than mixed-to-pure error: `ε_N^1 < ε̃_N^1`;
2. Pure-to-mixed robustness is strictly larger than mixed-to-pure robustness: `δ̃_N^1 < δ_N^1`;
3. Consequently, relative deterioration is strictly smaller for pure-to-mixed than for
   mixed-to-pure erasure: `ε_N^1 / δ_N^1 < ε̃_N^1 / δ̃_N^1`. -/
theorem erasure_single_use_asymmetry {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {N : ℕ} (hN : 0 < N) :
    errPM1 p N < errMP1 p N ∧
    robMP1 p N < robPM1 p N ∧
    errPM1 p N / robPM1 p N < errMP1 p N / robMP1 p N := by
  -- 1. Error inequality: `β_N^1 = p^N ∈ (0, 1)`, `β̃_N^1 = 1 - p^N`
  have hβ : betaPM p N 1 = p ^ N := (blochPM_single_use p).1 N
  have hβtilde : betaMP p N 1 = 1 - p ^ N := by
    rw [(blochMP_eq_one_sub_blochPM p 1 N).2, hβ]
  have hpN0 : 0 < p ^ N := pow_pos hp0 N
  have hpN1 : p ^ N < 1 := pow_lt_one₀ (le_of_lt hp0) hp1 (Nat.ne_of_gt hN)
  have hErr : errPM1 p N < errMP1 p N := by
    unfold errPM1 errMP1
    rw [hβ, hβtilde]
    have hsq := one_sub_lt_sqrt_one_sub_sq hpN0 hpN1
    linarith
  have hErrPM_nonneg : 0 ≤ errPM1 p N := by
    unfold errPM1
    rw [hβ]
    have hle : Real.sqrt (1 - (p ^ N) ^ 2) ≤ 1 :=
      calc Real.sqrt (1 - (p ^ N) ^ 2)
          ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith [sq_nonneg (p ^ N)])
        _ = 1 := Real.sqrt_one
    linarith
  -- 2. Robustness inequality: for every `k : Fin N`, `a = α_{k+1}^1 = (1 - p) p^k ∈ (0, 1)`
  have hFactor : ∀ k : Fin N,
      0 < (1 + alphaMP p (k.1 + 1) 1) / 2 ∧
      (1 + alphaMP p (k.1 + 1) 1) / 2 < (1 + Real.sqrt (1 - (alphaPM p (k.1 + 1) 1) ^ 2)) / 2 := by
    intro k
    have ha : alphaPM p (k.1 + 1) 1 = (1 - p) * p ^ k.1 := (blochPM_single_use p).2 k.1
    have hatilde : alphaMP p (k.1 + 1) 1 = 1 - (1 - p) * p ^ k.1 := by
      rw [(blochMP_eq_one_sub_blochPM p 1 (k.1 + 1)).1, ha]
    have ha0 : 0 < (1 - p) * p ^ k.1 := mul_pos (by linarith) (pow_pos hp0 k.1)
    have ha1 : (1 - p) * p ^ k.1 < 1 := by
      have hpk : p ^ k.1 ≤ 1 := pow_le_one₀ (le_of_lt hp0) (le_of_lt hp1)
      nlinarith
    rw [ha, hatilde]
    have hsq := one_sub_lt_sqrt_one_sub_sq ha0 ha1
    constructor <;> linarith
  have hRobMP_pos : 0 < robMP1 p N :=
    Finset.prod_pos (fun k _ => (hFactor k).1)
  have hRob : robMP1 p N < robPM1 p N := by
    unfold robMP1 robPM1
    have hprod_lt : ∀ {k : ℕ}, 0 < k → ∀ (f g : Fin k → ℝ),
        (∀ i, 0 < f i) → (∀ i, f i < g i) → ∏ i : Fin k, f i < ∏ i : Fin k, g i := by
      intro k hk
      induction k with
      | zero => omega
      | succ m ih =>
        intro f g hf hfg
        rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
        cases m with
        | zero =>
          simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
          exact hfg 0
        | succ m' =>
          have htail := ih (Nat.succ_pos m') (fun i => f i.succ) (fun i => g i.succ)
            (fun i => hf i.succ) (fun i => hfg i.succ)
          have hpos_tail : 0 ≤ ∏ i : Fin (m' + 1), f i.succ :=
            Finset.prod_nonneg (fun i _ => le_of_lt (hf i.succ))
          exact mul_lt_mul'' (hfg 0) htail (le_of_lt (hf 0)) hpos_tail
    exact hprod_lt hN _ _ (fun k => (hFactor k).1) (fun k => (hFactor k).2)
  have hRobPM_pos : 0 < robPM1 p N := lt_trans hRobMP_pos hRob
  -- 3. Relative deterioration inequality:
  have hRelDet : errPM1 p N / robPM1 p N < errMP1 p N / robMP1 p N := by
    have h1 : errPM1 p N / robPM1 p N < errMP1 p N / robPM1 p N :=
      div_lt_div_of_pos_right hErr hRobPM_pos
    have hErrMP_pos : 0 < errMP1 p N := lt_of_le_of_lt hErrPM_nonneg hErr
    have h2 : errMP1 p N / robPM1 p N < errMP1 p N / robMP1 p N :=
      div_lt_div_of_pos_left hErrMP_pos hRobMP_pos hRob
    exact lt_trans h1 h2
  exact ⟨hErr, hRob, hRelDet⟩

#print axioms sigmaN_antitone
#print axioms sigmaN_convex
#print axioms sigmaPerf_convex
#print axioms cnotMat_unitary
#print axioms cnot_unitary_constructor_irreversibility
#print axioms bloch_duality_sum_one
#print axioms bloch_duality_swap
#print axioms erasure_diagonal_duality
#print axioms erasure_single_use_asymmetry

end ConstructorTheory.Marletto.SzilardErasure
