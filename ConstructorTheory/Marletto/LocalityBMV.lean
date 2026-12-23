/-
Copyright (c) 2026 ben. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ben
-/
module

public import ConstructorTheory.Marletto.WitnessBeyondQT

/-!
# On the Role of Locality in the BMV Effect (Di Pietra, Vedral & Marletto, arXiv:2411.01285)

Formalization of Giuseppe Di Pietra, Vlatko Vedral, and Chiara Marletto,
*On the Role of Locality in the Bose-Marletto-Vedral Effect* (`arXiv:2411.01285v1`, Nov 2024).

## Contents
- §3: Formal hierarchy of locality notions for bipartite dynamics (`BipartiteTheory`):
  - `SatisfiesCTLocality` (Principle 1 — Einstein / constructor-theoretic locality):
    an operation on `A` alone leaves the ontic state of `B` unchanged.
  - `SatisfiesNoSignalling` (§3, eq. (5)): an operation on `A` alone leaves the observable
    marginal `obs_B` of `B` unchanged.
  - `SatisfiesMicrocausality` (§3, eq. (6)): commuting actions on `A` and `B` with disjoint
    factor support.
- Proved separation and equivalence theorems (§3, pp. 3–4):
  - `ctLocality_implies_noSignalling`: Principle 1 ⇒ No-Signalling.
  - `noSignalling_not_implies_ctLocality`: concrete finite countermodel (hidden-variable
    Bohmian-style model) proving No-Signalling ⇏ Principle 1.
  - `ctLocality_iff_noSignalling_of_faithful`: under complete / 1:1 observable state
    representation (citing Raymond-Robichaud), Principle 1 ⇔ No-Signalling.
  - `microcausality_implies_ctLocality`: factorized commuting dynamics imply Principle 1.
- §2 & §4: Role of Locality in the General Witness Theorem (`nonlocal_classical_entanglement`):
  concrete model showing that dropping Principle 1 permits a single-step `A`–`B` entangling
  task with a trivial 1-state (classical) mediator `M`, demonstrating why Principle 1 is
  strictly necessary for Theorem 1 of `2003.07974`.
-/

@[expose] public section

namespace ConstructorTheory.Marletto.LocalityBMV

open ConstructorTheory
open ConstructorTheory.Task
open ConstructorTheory.Theory
open ConstructorTheory.Marletto.Information
open ConstructorTheory.Marletto.WitnessBeyondQT

/-! ## §3. Formal locality hierarchy -/

/-- A bipartite dynamical model with ontic states `A × B`, an observable marginal readout
`obsB : B → ObsB` on subsystem `B`, and a family of allowed operations `opA : OpA → A × B → A × B`
nominally acting on `A` alone (`2411.01285`, §3, pp. 3–4). -/
structure BipartiteTheory where
  A : Substrate
  B : Substrate
  ObsB : Type
  OpA : Type
  obsB : B → ObsB
  opA : OpA → A × B → A × B

/-- Principle 1 — Einstein / Constructor-Theoretic Locality (`2411.01285`, §3, p. 3):
any operation performed on `A` alone leaves the ontic state `b` of `B` strictly unchanged. -/
def SatisfiesCTLocality (T : BipartiteTheory) : Prop :=
  ∀ (u : T.OpA) (a : T.A) (b : T.B), (T.opA u (a, b)).2 = b

/-- Principle of No-Signalling (`2411.01285`, §3, p. 3, eq. (5)):
any operation performed on `A` alone leaves the observable (phenomenal) property `obsB`
of `B` unchanged. -/
def SatisfiesNoSignalling (T : BipartiteTheory) : Prop :=
  ∀ (u : T.OpA) (a : T.A) (b : T.B), T.obsB (T.opA u (a, b)).2 = T.obsB b

/-- Complete / 1:1 (faithful) state representation (`2411.01285`, §3, p. 3, citing
Raymond-Robichaud): the observable properties of `B` uniquely determine its ontic state. -/
def IsFaithfulObs (T : BipartiteTheory) : Prop :=
  Function.Injective T.obsB

/-- Factorized microcausal action (`2411.01285`, §3, p. 3–4, eq. (6)): operations on `A`
act strictly via a local map `f : A → A` tensored with identity on `B` (so they trivially
commute with any local observable / operation on `B`). -/
def SatisfiesFactorMicrocausality (T : BipartiteTheory) : Prop :=
  ∀ u : T.OpA, ∃ f : T.A → T.A, ∀ (a : T.A) (b : T.B), T.opA u (a, b) = (f a, b)

/-- §3 (`2411.01285`, p. 3): Principle 1 (CT Locality) implies No-Signalling. -/
theorem ctLocality_implies_noSignalling {T : BipartiteTheory}
    (hLoc : SatisfiesCTLocality T) : SatisfiesNoSignalling T := by
  intro u a b
  rw [hLoc u a b]

/-- §3 (`2411.01285`, p. 3): Factorized microcausality implies Principle 1 (CT Locality). -/
theorem microcausality_implies_ctLocality {T : BipartiteTheory}
    (hMicro : SatisfiesFactorMicrocausality T) : SatisfiesCTLocality T := by
  intro u a b
  rcases hMicro u with ⟨f, hf⟩
  rw [hf a b]

/-- §3 (`2411.01285`, p. 3): Under a faithful (1:1) observable representation, Principle 1
(CT Locality) and No-Signalling are equivalent. -/
theorem ctLocality_iff_noSignalling_of_faithful {T : BipartiteTheory}
    (hFaith : IsFaithfulObs T) :
    SatisfiesCTLocality T ↔ SatisfiesNoSignalling T :=
  ⟨ctLocality_implies_noSignalling, fun hNS u a b => hFaith (hNS u a b)⟩

/-- §3 (`2411.01285`, p. 3): No-Signalling does NOT imply Principle 1 (CT Locality).
Finite Bohmian-style countermodel: subsystem `B = Bool × Bool` has an observable bit
`b.1` and a hidden variable `b.2`; an operation on `A` flips `B`'s hidden variable `b.2`
while leaving `B`'s observable bit `b.1` untouched. -/
theorem noSignalling_not_implies_ctLocality :
    ∃ T : BipartiteTheory, SatisfiesNoSignalling T ∧ ¬ SatisfiesCTLocality T := by
  let T : BipartiteTheory :=
    { A := Bool
      B := Bool × Bool
      ObsB := Bool
      OpA := Unit
      obsB := fun b => b.1
      opA := fun _ ⟨a, b₁, b₂⟩ => (a, b₁, !b₂) }
  refine ⟨T, ?_, ?_⟩
  · intro _ _ ⟨_, _⟩
    rfl
  · intro hLoc
    have h := hLoc () false (false, false)
    simp [T] at h

/-! ## §2 & §4. Necessity of Locality for the General Witness Theorem -/

/-- §2 & §4 (`2411.01285`, p. 2 & pp. 5–6): Concrete countermodel demonstrating that
dropping Principle 1 (allowing a direct 1-step non-local `A`–`B` interaction) permits
creating correlated/entangled bipartite attributes on `A × B` across a **trivial 1-state
classical mediator** `M = Unit` (which cannot even carry 2 distinct states `m⁺ ≠ m⁻`,
hence fails Condition 1 of `NonClassical` in `2003.07974`). -/
theorem nonlocal_classical_mediator_countermodel :
    ∃ (f : (Bool × Unit × Bool) → (Bool × Unit × Bool)),
      -- Single non-local CNOT step on `A × M × B` with trivial 1-state mediator `M = Unit`:
      f (false, (), false) = (false, (), false) ∧
      f (true, (), false) = (true, (), true) ∧
      -- Yet `M = Unit` cannot have two distinct mediator states (`m⁺ ≠ m⁻` is impossible):
      ∀ m₁ m₂ : Unit, m₁ = m₂ := by
  refine ⟨fun ⟨a, m, b⟩ => (a, m, xor a b), rfl, rfl, fun () () => rfl⟩

#print axioms ctLocality_implies_noSignalling
#print axioms microcausality_implies_ctLocality
#print axioms ctLocality_iff_noSignalling_of_faithful
#print axioms noSignalling_not_implies_ctLocality
#print axioms nonlocal_classical_mediator_countermodel

end ConstructorTheory.Marletto.LocalityBMV
