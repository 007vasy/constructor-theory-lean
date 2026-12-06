/-
Copyright (c) 2026 ben. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ben
-/
module

public import ConstructorTheory.ClosingTheGap
public import ConstructorTheory.SpeedLimit
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Order.Filter.AtTopBot.Finset
public import Mathlib.Topology.Order.OrderClosed

/-!
# Finite distinguishability of a bounded causal diamond (Chandrasekaran, arXiv:2611.34924v3)

Companion to `docs/reformulations/null-cone-quantization-CT-v2.md` (6 Dec 2026). Equation,
section and footnote numbers refer to **arXiv v3** (3 Dec 2026), not to v1.

Every physics input is a named hypothesis or a structure field; there is no `sorry` and no new
axiom. What is proved, and what is assumed:

1. `ClockedSubstrate`, `clock`, `mem_shell_iff`, `Θq`. ASSUMED STRUCTURE: a complex
   inner-product space with monotone, right-continuous clock shells `ℓ ↦ range 1[0,ℓ](ū*)`
   ((5.6)-(5.7)). The form (5.5) defines a self-adjoint clock on the closure `M` of its domain;
   that `M = K_A` is argued in App. C.2 and footnote 22, and v3 §7.2 says the full proof "remains
   to be done". MODELLING CHOICE: a read-out onto pairwise-disjoint outputs is possible iff its
   inputs are elementwise orthogonal.
2. `NullConeDiamond.fd` (L-NC1, conditional). ASSUMED: every clock shell is finite-dimensional
   (the §5.3 conclusion, (5.44c)). PROVED: `FDOn` with the clock reading as the resource, as a
   corollary of `SpeedLimit.orthogonal_family_finite`.
3. `finite_of_eventually_pos`, `GluedDiamond.fd`. The **logical skeleton of the §5.3 proof**.
   ASSUMED (structure fields): a Hilbert basis of each clock shell; (i) a closed-cut gluing
   postulate with a positive uncut amplitude, in the weak form "partial sums over finite sets of
   intermediate states are eventually positive"; (ii) the cycle construction, which in infinite
   dimension makes cofinally many partial sums `≤ 0`. PROVED: the basis is finite, hence every clock shell is
   finite-dimensional, hence `FDOn`. The order-theoretic step is short; the content is in which
   inputs it needs. Input (i) is *not* (4.52)-(4.53): those bound matrix elements between
   normalisable states, whereas closing the cut at `S` is a trace over `H_D`.
4. `card_le_of_trace_bound`. A non-asymptotic **count** in terms of a trace: with
   `ρ = ρ̃_D` (5.35b), `c = e^{-s*}` and `Z = Z_{D,1}` ((5.35c), (5.44b)) it reads
   `d_D ≤ e^{s*} Z_{D,1}`, `s* = πℓ²/(G_N ħ (1-ε)²)` (5.35a), once `d_D < ∞` supplies a finite
   orthonormal basis. v3 bounds `Z_{D,1}` only asymptotically, for large Schwarzschild black holes
   ((5.63), (5.67)), so this moves the open problem to one number.
5. `infShell_not_fd`. FD fails for an infinite-dimensional stand-in (every shell is ℓ²(ℕ)). It
   is NOT the JT space `L²([0,ℓ]) ⊗ H_φ` of (2.13c); it shows the hypothesis in (2) does the work.
-/

@[expose] public section

namespace ConstructorTheory

open scoped InnerProductSpace
open Filter Topology

/-! ## 1. Clocked substrates -/

/-- ASSUMED STRUCTURE: a complex inner-product space with monotone, right-continuous clock
shells `ℓ ↦ range 1[0,ℓ](ū*)`, trivial for `ℓ < 0` (the clock (5.4) is a positive operator). -/
structure ClockedSubstrate where
  H : Type
  [nacg : NormedAddCommGroup H]
  [ips : InnerProductSpace ℂ H]
  clockShell : ℝ → Submodule ℂ H
  mono : Monotone clockShell
  bot_of_neg : ∀ ℓ < 0, clockShell ℓ = ⊥
  rightCont : ∀ ℓ (v : H), (∀ ℓ' > ℓ, v ∈ clockShell ℓ') → v ∈ clockShell ℓ

attribute [instance] ClockedSubstrate.nacg ClockedSubstrate.ips

namespace ClockedSubstrate

variable (D : ClockedSubstrate)

/-- The substrate: non-zero vectors with some finite clock reading. Zero is excluded because
`orthogonal_family_finite` needs `v i ≠ 0`. -/
def S : Substrate := {v : D.H // v ≠ 0 ∧ ∃ ℓ, v ∈ D.clockShell ℓ}

/-- The clock as a real function on states, as `FDOn` needs. -/
noncomputable def clock (s : D.S) : ℝ := sInf {ℓ | s.1 ∈ D.clockShell ℓ}

theorem nonneg_of_mem {v : D.H} (hv : v ≠ 0) {ℓ : ℝ} (h : v ∈ D.clockShell ℓ) : 0 ≤ ℓ := by
  by_contra hl
  rw [D.bot_of_neg ℓ (lt_of_not_ge hl)] at h
  exact hv ((Submodule.mem_bot ℂ).1 h)

/-- PROVED: the sublevel sets of `clock` are exactly the clock shells (uses `rightCont`). -/
theorem mem_shell_iff (s : D.S) (e : ℝ) : s ∈ shell D.clock e ↔ s.1 ∈ D.clockShell e := by
  have hne : ({ℓ | s.1 ∈ D.clockShell ℓ} : Set ℝ).Nonempty := s.2.2
  have hbdd : BddBelow {ℓ | s.1 ∈ D.clockShell ℓ} := ⟨0, fun ℓ h => D.nonneg_of_mem s.2.1 h⟩
  constructor
  · intro h
    apply D.rightCont
    intro ℓ' hℓ'
    obtain ⟨a, ha, hlt⟩ := exists_lt_of_csInf_lt hne (lt_of_le_of_lt h hℓ')
    exact D.mono hlt.le ha
  · intro h
    exact csInf_le hbdd h

/-- Read-outs with disjoint outputs require elementwise-orthogonal inputs. -/
def OrthPairs (P : Set (Attribute D.S × Attribute D.S)) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, Disjoint p.2 q.2 → ∀ a ∈ p.1, ∀ b ∈ q.1, ⟪a.1, b.1⟫_ℂ = 0

/-- MODELLING CHOICE `Θq` ("distinguishable iff orthogonal"): on the diamond a constructor is
any set of pairs respecting `OrthPairs`. On other substrates the condition is vacuous. -/
def Θq : Theory where
  Constructor S := {P : Set (Attribute S × Attribute S) // ∀ h : S = D.S, D.OrthPairs (h ▸ P)}
  performs C := C.1

/-- PROVED: a perfectly distinguishable family of non-empty attributes on the diamond yields
pairwise-orthogonal non-zero representatives. -/
theorem orth_of_distinguishes {ι : Type} (x : ι → Attribute D.S) (hne : ∀ i, (x i).Nonempty)
    (hD : PerfectlyDistinguishes D.Θq x) :
    Pairwise (fun i j => ⟪((hne i).some.1 : D.H), (hne j).some.1⟫_ℂ = 0) := by
  obtain ⟨o, -, hdisj, C, hC⟩ := hD
  have horth : D.OrthPairs C.1 := C.2 rfl
  intro i j hij
  exact horth _ (hC ⟨i, rfl⟩) _ (hC ⟨j, rfl⟩) (hdisj hij) _ (hne i).some_mem _ (hne j).some_mem

end ClockedSubstrate

/-! ## 2. L-NC1 from a finite-dimensionality hypothesis -/

/-- A clocked substrate whose clock shells are finite-dimensional.
ASSUMED PHYSICS: Chandrasekaran (5.44c), `d_D = dim H_D < ∞`, for macroscopic diamonds in the
regime (5.31), with the fixed extension `ω` of §4.5 and the ordering of (5.4). Requiring it for
*every* `ℓ` presumes arbitrarily large smooth diamonds (`R_c = ∞`). -/
structure NullConeDiamond extends ClockedSubstrate where
  finiteDim : ∀ ℓ, FiniteDimensional ℂ (toClockedSubstrate.clockShell ℓ)

namespace NullConeDiamond

open ClockedSubstrate

variable (D : NullConeDiamond)

/-- PROVED (conditional L-NC1): `FDOn` for the diamond, with the clock reading as the resource.
The proof uses `N = dim` of the clock shell as the witness; `FDOn` exports only `∃ N`. -/
theorem fd : FDOn D.Θq D.S D.clock := by
  intro e
  have := D.finiteDim e
  refine ⟨Module.finrank ℂ (D.clockShell e), fun ι x hne hE hD => ?_⟩
  have hmem : ∀ i, (hne i).some ∈ x i := fun i => (hne i).some_mem
  exact SpeedLimit.orthogonal_family_finite (D.clockShell e) (fun i => (hne i).some.1)
    (fun i => (D.mem_shell_iff _ e).1 (hE i (hmem i))) (fun i => (hne i).some.2.1)
    (D.orth_of_distinguishes x hne hD)

end NullConeDiamond

/-! ## 3. The gluing skeleton of the §5.3 finiteness proof -/

/-- PROVED: the order-theoretic core of §5.3, in its weakest form. `Z s` is the partial gluing
amplitude summed over a finite set `s` of intermediate basis states on the cut at `S`.
* `hev` (ASSUMED): the partial sums are eventually positive along the net of finite sets. This is
  what a closed-cut gluing postulate ("closing this internal cut ... must reproduce the
  unnormalized amplitude on the uncut preparation", §5.3; App. E condition 1) gives when the
  uncut amplitude `Z[X]` is positive, whether it is finite (`finite_of_gluing`) or `+∞`
  (`finite_of_gluing_atTop`). §5.3 cites (4.52) for this, but (4.52)-(4.53) cover only matrix
  elements between normalisable states, not the closed trace at `S`.
* `cycles` (ASSUMED physics, (5.36)-(5.43); only needed for an infinite basis): every finite set
  of basis states lies inside a finite union of cycles whose partial amplitude is `≤ 0`.
Then the basis is finite. -/
theorem finite_of_eventually_pos {ι : Type} (Z : Finset ι → ℝ)
    (hev : ∀ᶠ t in atTop, 0 < Z t)
    (cycles : Infinite ι → ∀ s : Finset ι, ∃ t, s ≤ t ∧ Z t ≤ 0) : Finite ι := by
  by_contra hfin
  have hinf : Infinite ι := not_finite_iff_infinite.mp hfin
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.mp hev
  obtain ⟨t, hst, ht⟩ := cycles hinf s₀
  have := hs₀ t hst
  linarith

/-- PROVED: `finite_of_eventually_pos` when the partial sums converge to a finite, positive
uncut amplitude `Zuncut` (the reading of (5.43) with `Z[X] < ∞`). -/
theorem finite_of_gluing {ι : Type} (Z : Finset ι → ℝ) (Zuncut : ℝ)
    (glue : Tendsto Z atTop (𝓝 Zuncut)) (hpos : 0 < Zuncut)
    (cycles : Infinite ι → ∀ s : Finset ι, ∃ t, s ≤ t ∧ Z t ≤ 0) : Finite ι :=
  finite_of_eventually_pos Z (glue.eventually (lt_mem_nhds hpos)) cycles

/-- PROVED: `finite_of_eventually_pos` when the partial sums diverge to `+∞`. The sign argument
does not need the uncut normalisation to be finite. -/
theorem finite_of_gluing_atTop {ι : Type} (Z : Finset ι → ℝ) (glue : Tendsto Z atTop atTop)
    (cycles : Infinite ι → ∀ s : Finset ι, ∃ t, s ≤ t ∧ Z t ≤ 0) : Finite ι :=
  finite_of_eventually_pos Z (glue.eventually (eventually_gt_atTop 0)) cycles

/-- A clocked substrate together with the gluing data of §5.3. The paper runs the argument at a
macroscopic clock bound in the regime (5.31) and passes to shorter intervals by inclusion
(footnote 27), so the gluing fields are only required for `ℓ ≥ ℓ₀`. Requiring them for *every*
`ℓ ≥ ℓ₀` presumes arbitrarily large smooth diamonds (`R_c = ∞` in (5.31)).
`Z ℓ s` may be read as the unnormalised cut amplitude `Z_P[X]` of (5.43) or as the normalised
`⟨X⟩_P`; both readings satisfy the two fields below under the corresponding gluing postulate. -/
structure GluedDiamond extends ClockedSubstrate where
  ℓ₀ : ℝ
  idx : ℝ → Type
  basis : ∀ ℓ, HilbertBasis (idx ℓ) ℂ (toClockedSubstrate.clockShell ℓ)
  Z : ∀ ℓ, Finset (idx ℓ) → ℝ
  /-- ASSUMED, closed-cut gluing postulate plus physics. Cut-independence ("closing this internal
  cut ... must reproduce the unnormalized amplitude on the uncut preparation", §5.3, Fig. 29;
  App. E condition 1) applied to a *closed* cut at `S`, which is a trace over `H_D`, not a matrix
  element between normalisable states as in (4.52)-(4.53). Together with the one-loop input
  `⟨X⟩_{C_b} > 0` ((5.31)-(5.34), (5.41a)-(5.42b), App. D.2, App. F.3), it makes the partial sums eventually
  positive along the net of finite sets of basis states. -/
  glue_pos : ∀ ℓ ≥ ℓ₀, ∀ᶠ t in atTop, 0 < Z ℓ t
  /-- ASSUMED physics (only used for an infinite basis): the cycle construction of §5.3
  (Fig. 30; focusing area bound (5.26d), (5.35a)-(5.35c); boost-phase bound (5.37);
  (D.24)-(D.25); vacuum `δ_η ≠ 0` (5.39)) puts every finite set of basis states inside a finite
  union of cycles whose partial amplitude is `≤ 0` (5.43). The basis must be adapted to the
  partition of allowed areas used there. -/
  cycles : ∀ ℓ ≥ ℓ₀, Infinite (idx ℓ) → ∀ s : Finset (idx ℓ), ∃ t, s ≤ t ∧ Z ℓ t ≤ 0

namespace GluedDiamond

variable (D : GluedDiamond)

/-- PROVED: the gluing data force every clock shell to be finite-dimensional: for `ℓ ≥ ℓ₀` by
`finite_of_eventually_pos` ("Hence H_D is finite dimensional", §5.3, before (5.44a)), and for
`ℓ < ℓ₀` because the shell sits inside the `ℓ₀` shell (footnote 27). -/
theorem finiteDim (ℓ : ℝ) : FiniteDimensional ℂ (D.clockShell ℓ) := by
  have big : ∀ ℓ' ≥ D.ℓ₀, FiniteDimensional ℂ (D.clockShell ℓ') := by
    intro ℓ' h
    have hf : Finite (D.idx ℓ') :=
      finite_of_eventually_pos (D.Z ℓ') (D.glue_pos ℓ' h) (D.cycles ℓ' h)
    have := Fintype.ofFinite (D.idx ℓ')
    exact Module.Finite.of_basis (D.basis ℓ').toOrthonormalBasis.toBasis
  by_cases h : D.ℓ₀ ≤ ℓ
  · exact big ℓ h
  · have := big D.ℓ₀ le_rfl
    exact Submodule.finiteDimensional_of_le (D.mono (le_of_lt (lt_of_not_ge h)))

/-- The glued diamond as a `NullConeDiamond`: `finiteDim` is now derived. -/
def toNullConeDiamond : NullConeDiamond where
  toClockedSubstrate := D.toClockedSubstrate
  finiteDim := D.finiteDim

/-- PROVED: L-NC1 from the §5.3 gluing inputs (closed-cut gluing with a positive uncut amplitude,
and the cycle construction). -/
theorem fd : FDOn D.Θq D.S D.clock := D.toNullConeDiamond.fd

end GluedDiamond

/-! ## 4. A count in terms of a trace -/

/-- PROVED: if a weight `ρ` is at least `c > 0` on every unit vector of a subspace `W`, and the
total weight of every finite orthonormal family in `W` is at most `Z`, then every finite
orthonormal family in `W` has at most `Z / c` members. Read with `ρ = ρ̃_D = C_D† C_D` (5.35b),
`c = e^{-s*}` (from `Â ≤ 4πℓ²/(1-ε)²`, (5.26d), (5.35a)) and `Z = Z_{D,1}` (5.44b):
`d_D ≤ e^{s*} Z_{D,1}`. -/
theorem card_le_of_trace_bound {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (W : Submodule ℂ H) (ρ : H →L[ℂ] H) {c Z : ℝ} (hc : 0 < c)
    (hlow : ∀ u ∈ W, ‖u‖ = 1 → c ≤ RCLike.re ⟪u, ρ u⟫_ℂ)
    (htr : ∀ (κ : Type) [Fintype κ] (u : κ → H), Orthonormal ℂ u → (∀ k, u k ∈ W) →
      ∑ k, RCLike.re ⟪u k, ρ (u k)⟫_ℂ ≤ Z)
    {ι : Type} [Fintype ι] (v : ι → H) (hv : Orthonormal ℂ v) (hW : ∀ i, v i ∈ W) :
    (Fintype.card ι : ℝ) ≤ Z / c := by
  rw [le_div_iff₀ hc]
  calc (Fintype.card ι : ℝ) * c = ∑ _i : ι, c := by simp [mul_comm]
    _ ≤ ∑ i, RCLike.re ⟪v i, ρ (v i)⟫_ℂ :=
        Finset.sum_le_sum fun i _ => hlow (v i) (hW i) (hv.1 i)
    _ ≤ Z := htr ι v hv hW

/-! ## 5. An infinite-dimensional stand-in violates FD -/

/-- Stand-in: every non-negative clock shell is all of ℓ²(ℕ). This is NOT JT gravity: in (2.13c)
the shell at reading `ℓ > 0` is `L²([0,ℓ]) ⊗ H_φ`, and the infinite orthogonal family
(2.14a)-(2.14c) lives in it; at `ℓ = 0` it is `{0}`, unlike here. It only shows that `finiteDim` is doing the work. -/
noncomputable def infShell : ClockedSubstrate where
  H := lp (fun _ : ℕ => ℂ) 2
  clockShell ℓ := if 0 ≤ ℓ then ⊤ else ⊥
  mono := by
    intro a b hab
    by_cases ha : 0 ≤ a
    · simp [ha, le_trans ha hab]
    · simp [ha]
  bot_of_neg := by
    intro ℓ hℓ
    simp [not_le.mpr hℓ]
  rightCont := by
    intro ℓ v hv
    by_cases hℓ : 0 ≤ ℓ
    · simp [hℓ]
    · have h1 := hv (ℓ / 2) (by linarith)
      have hneg : ¬ (0 : ℝ) ≤ ℓ / 2 := by linarith
      simp only [hneg, ite_false, Submodule.mem_bot] at h1
      simp [hℓ, h1]

namespace InfShell

/-- ℓ²(ℕ), the carrier of the stand-in. -/
abbrev L2 : Type := lp (fun _ : ℕ => ℂ) 2

/-- The `n`-th basis vector of ℓ²(ℕ). -/
noncomputable def b (n : ℕ) : L2 := lp.single (E := fun _ : ℕ => ℂ) 2 n 1

theorem b_ne_zero (n : ℕ) : b n ≠ 0 := by
  intro h
  have h2 : (b n : ℕ → ℂ) n = 0 := by rw [h]; rfl
  simp [b] at h2

theorem inner_b (m n : ℕ) (h : m ≠ n) : ⟪b m, b n⟫_ℂ = 0 := by
  unfold b
  rw [lp.inner_single_left]
  simp [lp.single_apply, h]

theorem infShell_zero : infShell.clockShell 0 = ⊤ := by simp [infShell]; rfl

/-- The state `b n` of the stand-in substrate (clock reading 0). -/
noncomputable def st (n : ℕ) : infShell.S :=
  ⟨b n, b_ne_zero n, 0, by rw [infShell_zero]; exact Submodule.mem_top⟩

theorem st_injective : Function.Injective st := by
  intro m n h
  by_contra hmn
  have h1 : ⟪b m, b n⟫_ℂ = 0 := inner_b m n hmn
  have h2 : b m = b n := congrArg Subtype.val h
  rw [h2] at h1
  exact b_ne_zero n (inner_self_eq_zero.mp h1)

end InfShell

open InfShell in
/-- PROVED: FD fails for the stand-in. The basis vectors at clock reading 0 are perfectly
distinguishable and infinitely many. -/
theorem infShell_not_fd : ¬ FDOn infShell.Θq infShell.S infShell.clock := by
  intro hFD
  obtain ⟨N, hN⟩ := hFD 0
  let x : ℕ → Attribute infShell.S := fun n => {st n}
  have hdisj : Pairwise (fun i j => Disjoint (x i) (x j)) := by
    intro i j hij
    exact Set.disjoint_singleton.mpr (fun h => hij (st_injective h))
  have hposs : PerfectlyDistinguishes infShell.Θq x := by
    refine ⟨x, fun i => Set.singleton_nonempty _, hdisj, ?_⟩
    refine ⟨⟨(readout x x).pairs, ?_⟩, fun p hp => hp⟩
    intro h
    change infShell.OrthPairs (readout x x).pairs
    rintro p ⟨i, rfl⟩ q ⟨j, rfl⟩ hd a ha b hb
    have hij : i ≠ j := by
      rintro rfl
      exact Set.singleton_nonempty _ |>.ne_empty (disjoint_self.mp hd)
    rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb]
    exact inner_b i j hij
  have hE : ∀ i, x i ⊆ shell infShell.clock 0 := by
    intro i s hs
    rw [Set.mem_singleton_iff.mp hs, infShell.mem_shell_iff, infShell_zero]
    exact Submodule.mem_top
  have := (hN ℕ x (fun i => Set.singleton_nonempty _) hE hposs).1
  exact not_finite ℕ

end ConstructorTheory
