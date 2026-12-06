/-
Copyright (c) 2026 ben. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ben
-/
module

public import ConstructorTheory.ClosingTheGap
public import ConstructorTheory.CTRestatement
public import ConstructorTheory.Swarm.ThirdTask

/-!
# Review counterexamples (adversarial review, December 2026)

Machine-checked witnesses for the confirmed findings in
`docs/reviews/2026-12-gemini-adversarial.md`. Each theorem shows that a definition in the
library is weaker than its docstring or the paper it cites. Nothing here changes a definition;
the point is to pin the gaps down so that later fixes can be checked against them.

1. `functional_isQubitSuperinformation`: the classical deterministic theory satisfies
   `IsQubitSuperinformation`, using the zero vector as the blank.
2. `isometric_not_FDOn_qubit`: the "quantum" theory `isometric stdIp` violates `FDOn` on two
   qubits for every energy function, because `PerfectlyDistinguishes` only asks for disjoint
   output sets and the identity is an isometry.
3. `qclone_global_phase_impossible`: cloning `{|0⟩, -|0⟩}` (one physical state, two global
   phases) is impossible, because sharp states are vectors, not rays.
4. `functional_two_outputs_impossible`: a task with two alternative outputs for one input is
   *harder*, not easier: `Performs` reads the pairs conjunctively.
5. `thirdForbiddenTask_const`: any constant presentation satisfies `ThirdForbiddenTask`, so
   the principle has no non-degeneracy clause.
-/

@[expose] public section

namespace ConstructorTheory.Review

open ConstructorTheory ConstructorTheory.Theory

/-! ## 1. `IsQubitSuperinformation` holds classically -/

theorem kron_zero (ψ : Fin 2 → ℂ) : kron ψ (0 : Fin 2 → ℂ) = 0 := by
  funext p; simp [kron]

theorem kron_ket0_ne_kron_ket1 : kron ket0 ket0 ≠ kron ket1 ket1 := by
  intro h
  have := congrFun h (0, 0)
  simp [kron, ket0, ket1] at this

/-- The classical deterministic theory is a "qubit superinformation" theory in the sense of
`IsQubitSuperinformation`, with blank `0`: `{|0⟩}` and `{|1⟩}` are each cloned by a constant
map, and their union cannot be, because both inputs are the same state `0`. -/
theorem functional_isQubitSuperinformation : IsQubitSuperinformation functional := by
  refine ⟨{ket0}, {ket1}, 0, ⟨fun _ => kron ket0 ket0, ?_⟩, ⟨fun _ => kron ket1 ket1, ?_⟩, ?_⟩
  · rintro _ ⟨ψ, rfl, rfl⟩ _ _; rfl
  · rintro _ ⟨ψ, rfl, rfl⟩ _ _; rfl
  · rintro ⟨f, hf⟩
    have h0 : f (kron ket0 0) = kron ket0 ket0 :=
      hf (show (({kron ket0 0} : Set Qubit2), ({kron ket0 ket0} : Set Qubit2)) ∈
        (qcloneTask ({ket0} ∪ {ket1}) 0).pairs from ⟨ket0, Or.inl rfl, rfl⟩) rfl
    have h1 : f (kron ket1 0) = kron ket1 ket1 :=
      hf (show (({kron ket1 0} : Set Qubit2), ({kron ket1 ket1} : Set Qubit2)) ∈
        (qcloneTask ({ket0} ∪ {ket1}) 0).pairs from ⟨ket1, Or.inr rfl, rfl⟩) rfl
    rw [kron_zero] at h0 h1
    exact kron_ket0_ne_kron_ket1 (h0.symm.trans h1)

/-! ## 2. The isometric qubit theory violates `FDOn` -/

/-- The identity is a constructor of every isometric theory. -/
def idCon (ipS : (S : Substrate) → S → S → ℂ) (S : Substrate) : (isometric ipS).Constructor S :=
  ⟨id, fun _ _ => rfl⟩

/-- In `isometric ipS`, every pairwise-disjoint family of non-empty attributes is perfectly
distinguishable (read out onto itself by the identity). -/
theorem isometric_distinguishes {ipS : (S : Substrate) → S → S → ℂ} {S : Substrate} {ι : Type}
    (x : ι → Attribute S) (hne : ∀ i, (x i).Nonempty)
    (hx : Pairwise fun i j => Disjoint (x i) (x j)) :
    PerfectlyDistinguishes (isometric ipS) x :=
  ⟨x, hne, hx, idCon ipS S, by rintro _ ⟨i, rfl⟩; exact Set.mapsTo_id _⟩

/-- **FD fails for the repo's quantum model, for every energy function.** The continuum of
singletons `{r · (1, 1, 1, 1)}`, `r : ℝ` (pairwise non-orthogonal for `r ≠ 0`), is "perfectly
distinguishable" by the identity, and uncountably many of them share an energy bound. -/
theorem isometric_not_FDOn_qubit (E : Qubit2 → ℝ) : ¬ FDOn (isometric stdIp) Qubit2 E := by
  classical
  intro hFD
  let v : ℝ → Qubit2 := fun r _ => (r : ℂ)
  have hv : Function.Injective v := by
    intro r s h
    have := congrFun h (0, 0)
    simpa [v] using this
  -- Some energy level `n` holds infinitely many of the states `v r`.
  have hcover : (Set.univ : Set ℝ) = ⋃ n : ℕ, {r | |E (v r)| ≤ n} := by
    ext r
    simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
    exact exists_nat_ge (|E (v r)|)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ({r | |E (v r)| ≤ n} : Set ℝ).Infinite := by
    by_contra h
    push Not at h
    have : (Set.univ : Set ℝ).Countable := by
      rw [hcover]
      exact Set.countable_iUnion fun n => (h n).countable
    exact Cardinal.not_countable_real this
  obtain ⟨N, hN⟩ := hFD n
  let I := {r | |E (v r)| ≤ n}
  let x : I → Attribute Qubit2 := fun r => {v r.1}
  have hD : PerfectlyDistinguishes (isometric stdIp) x :=
    isometric_distinguishes x (fun r => ⟨_, rfl⟩) (by
      intro r s hrs
      simp only [x, Set.disjoint_singleton]
      exact fun h => hrs (Subtype.ext (hv h)))
  have hfin := (hN I x (fun r => ⟨_, rfl⟩) (fun r => by
    intro s hs
    simp only [x, Set.mem_singleton_iff] at hs
    subst hs
    exact (le_abs_self _).trans (show |E (v r.1)| ≤ n from r.2)) hD).1
  exact hn (Set.finite_coe_iff.mp hfin)

/-! ## 3. Global phase: vectors, not rays -/

theorem ip_ket0_neg_ket0 : ip ket0 (-ket0) = -1 := by
  simp [ip, ket0, dotProduct, Fin.sum_univ_two]

/-- Cloning `{|0⟩, -|0⟩}` onto `|0⟩` is impossible in the isometric theory, although `|0⟩`
and `-|0⟩` are the same physical state. -/
theorem qclone_global_phase_impossible :
    (isometric stdIp).Impossible (qcloneTask {ket0, -ket0} ket0) :=
  qclone_impossible_of_overlap stdIp_qubit2 ip_ket0_ket0
    (by rw [ip_ket0_neg_ket0]; norm_num) (by rw [ip_ket0_neg_ket0]; norm_num)

/-! ## 4. Alternative outputs are read conjunctively -/

/-- The task "send `Bool` to `{true}` or to `{false}`" (Deutsch 2013, §1.1 reading: either
output is acceptable) is impossible in the deterministic theory, although the identity, or
any map at all, delivers one of the two outputs. -/
theorem functional_two_outputs_impossible :
    functional.Impossible
      (⟨{((Set.univ : Set Bool), ({true} : Set Bool)), (Set.univ, {false})}⟩ : Task Bool) := by
  rintro ⟨f, hf⟩
  have ht : Set.MapsTo f Set.univ {true} := hf (Or.inl rfl)
  have hfl : Set.MapsTo f Set.univ {false} := hf (Or.inr rfl)
  have a := ht (Set.mem_univ true)
  have b := hfl (Set.mem_univ true)
  simp only [Set.mem_singleton_iff] at a b
  exact absurd (a.symm.trans b) (by decide)

/-! ## 5. `ThirdForbiddenTask` is satisfied by forgetting everything -/

/-- A constant presentation satisfies T3 in the deterministic theory: it "cannot distinguish"
a configuration from its permutations because it cannot distinguish anything. -/
theorem thirdForbiddenTask_const {α S : Type} {n : ℕ} (s₀ : S) :
    Swarm.ThirdForbiddenTask (α := α) functional (fun _ : Swarm.Config α n => s₀) := by
  intro v σ o o' hout
  unfold Swarm.permutationDistinguishTask
  exact distinguish_impossible_of_overlap hout ⟨s₀, rfl, rfl⟩

#print axioms functional_isQubitSuperinformation
#print axioms isometric_not_FDOn_qubit
#print axioms qclone_global_phase_impossible
#print axioms functional_two_outputs_impossible
#print axioms thirdForbiddenTask_const

end ConstructorTheory.Review
