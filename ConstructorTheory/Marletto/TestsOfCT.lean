/-
Copyright (c) 2026 ben. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ben
-/
module

public import ConstructorTheory.Models
public import ConstructorTheory.Marletto.Information
public import ConstructorTheory.Marletto.Thermodynamics
public import ConstructorTheory.Marletto.WitnessBeyondQT
public import ConstructorTheory.Marletto.Time
public import Mathlib.Analysis.InnerProductSpace.Subspace

/-!
# Tests of Constructor Theory (Marletto, Deutsch & Vedral, arXiv:2606.07352)

Formalization of the self-contained mathematical results and candidate principle in
Chiara Marletto, David Deutsch, and Vlatko Vedral, *Tests of constructor theory*
(`arXiv:2606.07352v1`, June 2026).

Most of `2606.07352` (§§1–4.2) is a survey of experimental tests of prior constructor
theory papers (whose full formalizations live in `Information`, `Life`, `Probability`,
`Thermodynamics`, `QuantiseEverything`, `WitnessBeyondQT`, `Irreversibility`, and `Time`).
This module formalizes the two self-contained formal contributions of `2606.07352`:

1. **Appendix A.2 (pp. 30–31, eqs. (4)–(6))**: Quantum-mechanical constructor subspaces.
   Given a bilinear tensor map `t : H_C →ₗ[ℂ] H_S →ₗ[ℂ] H_tot`, linear unitary evolution
   `U : H_tot →ₗ[ℂ] H_tot`, input subset `Σ_X ⊆ H_S`, and target subspace `Target ≤ H_tot`,
   the set `V_T` of single-use constructor states (eq. (4)) is a complex linear subspace
   (`V_T_submodule`), and the supremum `V_{C_T}` of all invariant constructor subspaces
   `W_T ≤ V_T` (eqs. (5)–(6)) is a complex linear subspace (`V_CT_submodule`).
2. **§4.3 (p. 27)**: The candidate *Ultimate Principle of Constructor Theory* (generalized
   Carathéodory principle): in every neighborhood of every possible task, there exists an
   impossible task (`CaratheodoryUltimatePrinciple`). Proved equivalent to empty interior
   of the set of possible tasks (`caratheodory_iff_interior_empty`) and density of the set
   of impossible tasks (`caratheodory_iff_impossible_dense`), and separated on toy theories
   (`omnipotent_fails_caratheodory`, `vacuous_satisfies_caratheodory`).
-/

@[expose] public section

namespace ConstructorTheory.Marletto.TestsOfCT

open ConstructorTheory
open ConstructorTheory.Theory

/-! ## Appendix A.2. Quantum constructor subspaces (Eqs. (4)–(6)) -/

/-- Appendix A.2, eq. (4) (`2606.07352`, p. 30): The single-use constructor subspace
`V_T = {ψ ∈ H_C | ∀ x ∈ Σ_X, U (t ψ x) ∈ Target}` is a complex linear subspace
(`Submodule ℂ H_C`) of `H_C`. -/
def V_T_submodule
    {H_C H_S H_tot : Type}
    [AddCommGroup H_C] [Module ℂ H_C]
    [AddCommGroup H_S] [Module ℂ H_S]
    [AddCommGroup H_tot] [Module ℂ H_tot]
    (t : H_C →ₗ[ℂ] H_S →ₗ[ℂ] H_tot)
    (U : H_tot →ₗ[ℂ] H_tot)
    (SX : Set H_S)
    (Target : Submodule ℂ H_tot) : Submodule ℂ H_C where
  carrier := {ψ : H_C | ∀ x ∈ SX, U (t ψ x) ∈ Target}
  zero_mem' := fun x _ => by simp
  add_mem' := fun {ψ₁ ψ₂} h₁ h₂ x hx => by
    simp only [map_add, LinearMap.add_apply]
    exact Target.add_mem (h₁ x hx) (h₂ x hx)
  smul_mem' := fun c {ψ} hψ x hx => by
    simp only [map_smul, LinearMap.smul_apply]
    exact Target.smul_mem c (hψ x hx)

/-- Appendix A.2, eq. (5) (`2606.07352`, p. 30): A subspace `W ≤ V_T` is *constructor-
invariant* with respect to an output rule `OutSub : Submodule ℂ H_C → Submodule ℂ H_tot`
(modeling `W ⊗ Σ(Y^(S))`) if `∀ ψ ∈ W, ∀ x ∈ SX, U (t ψ x) ∈ OutSub W`. -/
def IsConstructorInvariant
    {H_C H_S H_tot : Type}
    [AddCommGroup H_C] [Module ℂ H_C]
    [AddCommGroup H_S] [Module ℂ H_S]
    [AddCommGroup H_tot] [Module ℂ H_tot]
    (t : H_C →ₗ[ℂ] H_S →ₗ[ℂ] H_tot)
    (U : H_tot →ₗ[ℂ] H_tot)
    (SX : Set H_S)
    (Target : Submodule ℂ H_tot)
    (OutSub : Submodule ℂ H_C → Submodule ℂ H_tot)
    (W : Submodule ℂ H_C) : Prop :=
  W ≤ V_T_submodule t U SX Target ∧
  ∀ ψ ∈ W, ∀ x ∈ SX, U (t ψ x) ∈ OutSub W

/-- Appendix A.2, eq. (6) (`2606.07352`, p. 31): The constructor subspace `V_{C_T}` is the
supremum (span of the union) of all constructor-invariant subspaces `W ≤ V_T`. -/
noncomputable def V_CT_submodule
    {H_C H_S H_tot : Type}
    [AddCommGroup H_C] [Module ℂ H_C]
    [AddCommGroup H_S] [Module ℂ H_S]
    [AddCommGroup H_tot] [Module ℂ H_tot]
    (t : H_C →ₗ[ℂ] H_S →ₗ[ℂ] H_tot)
    (U : H_tot →ₗ[ℂ] H_tot)
    (SX : Set H_S)
    (Target : Submodule ℂ H_tot)
    (OutSub : Submodule ℂ H_C → Submodule ℂ H_tot) : Submodule ℂ H_C :=
  sSup {W : Submodule ℂ H_C | IsConstructorInvariant t U SX Target OutSub W}

/-- Appendix A.2 (`2606.07352`, p. 31): `V_{C_T} ≤ V_T` and, whenever `OutSub` is
monotone (`W₁ ≤ W₂ → OutSub W₁ ≤ OutSub W₂`), `V_{C_T}` is itself constructor-invariant
(hence the unique largest constructor-invariant subspace of `H_C`). -/
theorem V_CT_is_largest_invariant
    {H_C H_S H_tot : Type}
    [AddCommGroup H_C] [Module ℂ H_C]
    [AddCommGroup H_S] [Module ℂ H_S]
    [AddCommGroup H_tot] [Module ℂ H_tot]
    (t : H_C →ₗ[ℂ] H_S →ₗ[ℂ] H_tot)
    (U : H_tot →ₗ[ℂ] H_tot)
    (SX : Set H_S)
    (Target : Submodule ℂ H_tot)
    (OutSub : Submodule ℂ H_C → Submodule ℂ H_tot)
    (hMono : Monotone OutSub) :
    IsConstructorInvariant t U SX Target OutSub
      (V_CT_submodule t U SX Target OutSub) := by
  set S := {W : Submodule ℂ H_C | IsConstructorInvariant t U SX Target OutSub W}
  have hLe : sSup S ≤ V_T_submodule t U SX Target :=
    sSup_le (fun W hW => hW.1)
  refine ⟨hLe, fun ψ hψ x hx => ?_⟩
  -- Every `W ∈ S` maps `t ψ x` into `OutSub W ≤ OutSub (sSup S)`; hence so does `sSup S`!
  have hInvSub : sSup S ≤ V_T_submodule t U SX (OutSub (sSup S)) := by
    refine sSup_le (fun W hW => ?_)
    intro φ hφ y hy
    exact hMono (le_sSup hW) (hW.2 φ hφ y hy)
  exact hInvSub hψ x hx

/-! ## §4.3. Candidate Ultimate Principle: Generalized Carathéodory Principle (p. 27) -/

/-- §4.3 (`2606.07352`, p. 27 — Generalized Carathéodory Principle):
Given a topology on `Task S`, in the vicinity (every neighborhood) of every possible task,
there exist tasks that are impossible. -/
def CaratheodoryUltimatePrinciple (Θ : Theory) (S : Substrate)
    [TopologicalSpace (Task S)] : Prop :=
  ∀ T : Task S, Θ.Possible T → T ∈ closure {A : Task S | Θ.Impossible A}

/-- §4.3: The generalized Carathéodory principle holds iff the set of possible tasks has
empty interior (`interior {A | Θ.Possible A} = ∅`). -/
theorem caratheodory_iff_interior_empty (Θ : Theory) (S : Substrate)
    [TopologicalSpace (Task S)] :
    CaratheodoryUltimatePrinciple Θ S ↔
      interior {A : Task S | Θ.Possible A} = ∅ := by
  have hCompl : {A : Task S | Θ.Impossible A} = ({A : Task S | Θ.Possible A})ᶜ := rfl
  constructor
  · intro hCar
    rw [Set.eq_empty_iff_forall_notMem]
    intro T hT
    have hPoss : Θ.Possible T := interior_subset hT
    have hClos : T ∈ closure ({A : Task S | Θ.Possible A})ᶜ := hCar T hPoss
    rw [closure_compl] at hClos
    exact hClos hT
  · intro hInt T _
    rw [hCompl, closure_compl, hInt, Set.compl_empty]
    exact Set.mem_univ T

/-- §4.3: Equivalently, the generalized Carathéodory principle holds iff the set of
impossible tasks is dense in `Task S`. -/
theorem caratheodory_iff_impossible_dense (Θ : Theory) (S : Substrate)
    [TopologicalSpace (Task S)] :
    CaratheodoryUltimatePrinciple Θ S ↔
      Dense {A : Task S | Θ.Impossible A} := by
  rw [caratheodory_iff_interior_empty]
  have hCompl : {A : Task S | Θ.Impossible A} = ({A : Task S | Θ.Possible A})ᶜ := rfl
  rw [hCompl, dense_iff_closure_eq, closure_compl, Set.compl_univ_iff]

/-- Separation test: `omnipotent` (where every task is possible) fails the
generalized Carathéodory principle for every topology on `Task S`. -/
theorem omnipotent_fails_caratheodory (S : Substrate) [TopologicalSpace (Task S)] :
    ¬ CaratheodoryUltimatePrinciple omnipotent S := by
  rw [caratheodory_iff_interior_empty]
  have hall : {A : Task S | omnipotent.Possible A} = Set.univ := by
    ext A
    exact ⟨fun _ => Set.mem_univ A, fun _ => omnipotent_possible A⟩
  rw [hall, interior_univ]
  intro h
  have hmem : Task.empty S ∈ (∅ : Set (Task S)) := h ▸ Set.mem_univ (Task.empty S)
  exact hmem

/-- Separation test: a vacuous theory with no constructors (`∀ S, Empty`) satisfies the
generalized Carathéodory principle for every topology on `Task S`. -/
theorem vacuous_satisfies_caratheodory (S : Substrate) [TopologicalSpace (Task S)] :
    CaratheodoryUltimatePrinciple
      ⟨fun _ => Empty, fun e => Empty.elim e⟩ S := by
  intro T hPoss
  rcases hPoss with ⟨e, _⟩
  exact Empty.elim e

#print axioms V_T_submodule
#print axioms V_CT_is_largest_invariant
#print axioms caratheodory_iff_interior_empty
#print axioms caratheodory_iff_impossible_dense
#print axioms omnipotent_fails_caratheodory
#print axioms vacuous_satisfies_caratheodory

end ConstructorTheory.Marletto.TestsOfCT
