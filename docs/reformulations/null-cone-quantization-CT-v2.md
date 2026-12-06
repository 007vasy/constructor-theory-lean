# Chandrasekaran's null-cone quantization in constructor theory, v2 (retry, 6 Dec 2026)

Source: Venkatesa Chandrasekaran, *An algebraic quantization of gravity from the null cone*,
[arXiv:2611.34924](https://arxiv.org/abs/2611.34924). **This note uses v3** (revised 3 Dec 2026,
115 pp; the PDF is dated 23 Nov 2026; v1 was submitted 25 Nov 2026 UTC). Every equation, section,
figure and footnote number below is a **v3** number, checked against a text extraction of the v3 PDF.
The first pass, [`null-cone-quantization-CT.md`](null-cone-quantization-CT.md) (27 Nov), was written
against **v1** (83 pp). v2 and v3 added §4.2, §§4.5–4.7, §5.1, §5.5, §7 and App. F, so its
equation numbers are stale (map below).

Time: David Deutsch and Chiara Marletto, *Constructor theory of time*,
[arXiv:2505.08692](https://arxiv.org/abs/2505.08692) (v3, June 2026), published in J. Phys. Commun.
**10** (Nov 2026), [doi:10.1088/2399-6528/aebd39](https://doi.org/10.1088/2399-6528/aebd39).
"D&M (8)" etc. are its numbered conditions.

Lean: [`ConstructorTheory/NullCone.lean`](../../ConstructorTheory/NullCone.lean), imported by the
root `ConstructorTheory.lean`. No `sorry`; the harness passes (§6).

**How this pass was made.** Retried with Gemini 4 Neon (High) as a second model family, through the
Antigravity CLI, in two adversarial rounds plus a review round. Gemini was used as an advisor;
every claim kept here was checked against the v3 text. Raw outputs are not in the repo.

## 0. Verdict

**A sharper reframing, not a derivation.** The finiteness of a bounded causal diamond's Hilbert
space does **not** follow from constructor-theoretic (CT) principles, nor from the paper's own
axioms for Lorentzian amplitudes (App. E) alone. What this pass adds:

1. **App. E is circular for this purpose.** Condition 5 at the corner of a bounded-clock diamond,
   with `H_Σ = H_D` and `g(K̂) = 1` on the bounded boost spectrum, reduces through (E.5) and
   (E.15a) to the statement `Tr 1_{H_D} < ∞` (cf. (E.17)). App. E.3 says so: "in (5.44c), we proved `d_D = dim H_D < ∞` … We can
   therefore choose … `F_{Σ,g} = g(K̂) = 1`". E.3 verifies condition 5 only for `H_Σ = H_D` or
   `H_∂`. On the full space `H_ω` it would fail for the boost generator, since at fixed area the
   Fock space `K_A` is infinite-dimensional (§7.2); this last step is our inference. App. E is
   neutral about which Hilbert space sits on a cut; the physics (focusing, clock restriction)
   decides that.
2. **The §5.3 proof has a precise logical skeleton**, now formalised: (i) a *closed-cut* gluing
   postulate with a positive uncut amplitude, plus (ii) a cycle construction that, in infinite
   dimension, makes cofinally many partial sums `≤ 0` (5.43). Together they force a finite basis
   (`finite_of_eventually_pos`, `GluedDiamond.fd`).
3. **Input (i) is stronger than what the paper cites.** §5.3 justifies it "by (4.52)", but
   (4.52)–(4.53) bound sums of matrix elements "for any two fixed external states of finite norm"
   (§4.8). Closing the cut at `S` instead sews each ket to its own bra (Fig. 31), which is a
   **trace** over `H_D`. Three readings:
   - If the uncut normalisation `Tr(C_b†C_b)` is assumed finite, the boost argument is
     redundant: `e^{-s*} m_{b,D} ≤ C_b†C_b` on `H_D` (5.35c) already gives
     `d_D ≤ e^{s*} Tr(C_b†C_b)/m_{b,D}`. But then the input is equivalent to the conclusion.
     The one-loop computations give only the ratio `Z(j_L, j_R)/Z(0,0)` (D.17), not `Z(0,0) < ∞`.
   - If the postulate is read as "partial sums tend to a positive limit, possibly `+∞`", or as
     "the normalised cut expectations `⟨X⟩_P` tend to `⟨X⟩_{C_b} > 0`", the sign argument is
     needed and is **not circular**. Neither form follows from (4.52)–(4.53). It is an extra
     axiom about closed cuts.
   - The Lean field `glue_pos` ("eventually positive") covers both non-circular readings.
4. **Count.** With (5.35c) and (5.44b), `d_D ≤ e^{s*} Z_{D,1}`, `s* = πℓ(D)²/(G_N ħ (1−ε)²)`
   (5.35a). That is a non-asymptotic bound *in terms of `Z_{D,1}`*, which v3 controls only
   asymptotically and only for large Schwarzschild black holes ((5.63), (5.67)). It is formalised
   abstractly as `card_le_of_trace_bound`. There is still no rigorous explicit `N(ℓ)`; a one-loop
   lead is in §7, item 3.
5. **Timers.** The light-ray clock is not a D&M timer. The most that can be said is
   in terms of an *external, approximate* reference timer (§5).

**Blocked on two things.**
1. A task-level principle that ties distinguishability inside a spacetime-region substrate to an
   unavoidable cost in the region's geometric duration: the CT counterpart of focusing
   (`Ξ ≥ 0` (3.26c), area bound (5.26d)). It must not simply postulate L-NC1.
2. A task-level replacement for the numerical second half of §5.3. Focusing bounds only the corner
   **area**; at fixed area the Fock space `K_A` is still infinite-dimensional (§7.2). What turns
   the area bound into a dimension bound is the closed-cut convergence, the signed observable `X`,
   the boost weight `e^{−Â/4G_Nħ}` and the boost correlator, none of which is a task statement.

Failing (2), FD for bounded diamonds enters CT as a primitive principle, not a theorem.

## 1. Derived vs assumed

| Step | Statement | Status | Class | v3 source |
| --- | --- | --- | --- | --- |
| S1 | A perfectly distinguishable family of non-empty attributes has pairwise-orthogonal representatives | **Modelling choice** (`Θq`); `orth_of_distinguishes` proved from it | Modelling | Standard quantum criterion |
| S2 | Clock shells `range 1[0,ℓ](ū*)` are monotone, right-continuous, trivial below 0 | **Assumed** (structure) | Technical | (5.4)–(5.7). The form (5.5) defines a self-adjoint clock on the closure `M` of its domain; that `M = K_A` is argued (App. C.2, fn 22) but §7.2 says the full proof "remains to be done" |
| S3 | Sublevel sets of the clock equal the shells | **Proved** (`mem_shell_iff`) | — | — |
| S4 | Closed-cut gluing: the cut amplitude at `S` approaches the uncut one (finite or `+∞`), so partial sums are eventually positive | **Assumed** (`glue_pos`) | CT-flavoured composition principle, but about real-valued amplitudes | §5.3 before Fig. 30, Figs. 29, 31; App. E cond. 1. **Not** implied by (4.52)–(4.53) |
| S5 | `⟨X⟩_{C_b} > 0` for `X = Δ_ηÔ − (δ_η/2)1` | **Assumed** (inside `glue_pos`) | 4D physics, one loop | (5.31)–(5.34), (5.41a)–(5.42b), App. D.2; at finite `G_N`, App. F.3 ((F.15)–(F.17f), fn 35–36) |
| S6 | Infinite `H_D` ⇒ cofinal finite unions of cycles with `Z_P[X] ≤ 0` | **Assumed** (`cycles`) | 4D physics | Fig. 30, (5.26d), (5.35a)–(5.35c), (5.37), (5.39), (5.43), (D.24)–(D.25) |
| S7 | S4 + S6 ⇒ finite basis ⇒ finite-dimensional shells | **Proved** (`finite_of_eventually_pos`, `GluedDiamond.finiteDim`) | — | "Hence `H_D` is finite dimensional" (§5.3); fn 27 for shorter intervals |
| S8 | Finite-dimensional shells ⇒ FD (task (b) impossible at bounded clock) | **Proved** (`NullConeDiamond.fd`, `GluedDiamond.fd`) | — | — |
| S9 | `e^{-s*} ≤ ρ̃_D ≤ 1` on `H_D` (and `C_b†C_b ≥ e^{-s*} m_{b,D}`) | **Assumed** | 4D physics (focusing + boost weight) | (5.26d), (5.28b), (5.35a)–(5.35c) |
| S10 | Weight ≥ `c` per state and total ≤ `Z` ⇒ at most `Z/c` states | **Proved** (`card_le_of_trace_bound`) | — | gives `d_D ≤ e^{s*} Z_{D,1}` with (5.44b) |
| S11 | Explicit `N(ℓ)` | **Not available** | — | Only large-Schwarzschild asymptotics (5.63), (5.67), (5.69); one-loop per-area count (D.46c); one-loop trace check (D.47)–(D.49) |
| S12 | Without 4D focusing, FD fails | **Proved for a stand-in** (`infShell_not_fd`); for JT, the paper's (2.14a)–(2.14c), (2.17b) | Variation test | §2.2 |
| — | Choice of pure extension `ω`; clock ordering | **Assumed, open in the paper** | Representation | §4.5, fn 25, §7.1; §7.3 |
| — | Existence of states with allowed clock readings | **Argued, with a heuristic** | All orders in `ħ`; heuristic at finite `G_N`, `ħ` | (5.9)–(5.25), (C.16e); fn 23 calls one step "a heuristic" |

## 2. App. E as possible/impossible tasks

App. E.1 states five conditions on amplitudes `ζ_L` of closed configurations. Restated with cuts
as substrates, cobordisms as tasks, gluing as serial composition, disjoint union as parallel
composition, orientation reversal as task transpose:

| Condition | CT restatement | Fidelity |
| --- | --- | --- |
| 1. Diffeomorphism invariance (cut-independence, associativity of gluing) | Decompositions of one configuration into tasks along different cuts define the same task; serial composition is associative | **Lossy.** CT keeps the possibility status, not the equality of complex amplitudes. §5.3 uses the amplitude equality |
| 2. Reality, positivity (E.1a)–(E.1c) | Only a shadow: transpose is an involution | **Not expressible.** Gram positivity over complex coefficients |
| 3. Factorisation (E.2) | Parallel composition, locality | **Lossy.** `ζ(M ⊔ N) = ζ(M)ζ(N)` is an identity of numbers |
| 4. Continuous unitary evolution (E.3) | Evolution tasks are reversible and compose additively | **Lossy.** A real time parameter is what D&M avoid; continuity is numerical |
| 5. Spectrum and finiteness (E.4a)–(E.5), yielding (E.7b) in E.2 | Only "preparing energy below `E_{0,Σ}` is impossible" | **Not expressible.** Finiteness of `ν_Σ(I)` is a quantitative trace bound |

Conditions 2, 4 and 5 are irreducibly numerical. Gemini's round 1 also noted that on an abstract
algebra a finite trace need not mean finite rank (a type II₁ factor), and that multi-boundary
positivity plus factorisation is what forces type I. For `H_D` this is moot: `ω` is pure, and
`P_D π_ω(A)'' P_D = B(H_D)` ((4.28), and §5.2 just after (5.25)).

## 3. The §5.3 argument, step by step (v3)

1. `H_D = P_D H_ω`, `P_D = 1[0,ℓ(D)](ū*)` ((5.6)–(5.7)). `ū*` commutes with `Â`.
2. Focusing: `ū* ≥ (1−ε)(Â/4π)^{1/2}`, so `0 ≤ P_D Â P_D ≤ 4πℓ(D)²/(1−ε)² P_D` ((5.26a)–(5.26d)).
   This promotes the classical bound (`Ξ ≥ 0` (3.26c), Cauchy–Schwarz on `S`) to operators through
   the positive ordering (5.4)–(5.5) and `[ū*, Â] = 0`.
3. Imaginary boost (real boost (5.27)): `C_D = U e^{−Â/(8G_Nħ)} P_D`,
   `C_D†C_D = P_D e^{−Â/(4G_Nħ)} P_D` ((5.28a)–(5.28b)).
   With the Gaussian `f_b` (5.30): `e^{−s*} m_{b,D} 1 ≤ m_{b,D} ρ̃_D ≤ C_b†C_b = f_b(ŝ) ρ̃_D ≤ ρ̃_D ≤ 1`
   (5.35c), with `s* = πℓ(D)²/(G_Nħ(1−ε)²)` (5.35a) and `ρ̃_D = C_D†C_D` (5.35b).
4. Regime `ℓ_P ≪ Δu ≪ d ≪ b ≪ R_c` (5.31); one-loop two-point function ((5.32)–(5.34)).
5. If `dim H_D = ∞`, one narrow area interval carries a spectral subspace of full dimension; cycles
   of length `r` with at most one vector outside it (Fig. 30) make the boost act almost by a phase
   on every finite union of cycles, so `|⟨Δ_ηÔ⟩_P| ≤ δ_η/2` ((5.37), (D.24)–(D.25)).
6. `X = Δ_ηÔ − (δ_η/2)1` has `⟨X⟩_{C_b} > 0` on the uncut preparation ((5.42a)–(5.42b)), while
   `Z_P[X] ≤ 0` for every non-empty finite union of cycles (5.43).
7. "Every basis vector belongs to a cycle, so gluing at `S` requires these partial sums to approach
   the uncut amplitude `Z[X]` by (4.52). Their sign in (5.43) makes this impossible. Hence `H_D`
   is finite dimensional."

Step 7 is where the closed-cut postulate enters (§0, item 3). §5.3 itself states only
`≤ δ_η/2` and `Z_P[X] ≤ 0`, which is enough. App. D.2, after (D.25), chooses `Δs` and `r` so the
bound is strictly *less than* `|δ_η|/2` uniformly in `P`; with the weight bound in (5.35c) that
gives `Z_P[X] → −∞` as the rank of `P` grows (Gemini's round-2 point, which we first doubted and
then confirmed).

## 4. Inputs, classified

| Input | Class | Where |
| --- | --- | --- |
| Cut-independence of gluing (closed form) | (A) CT-flavoured, but used as an equality of real amplitudes | App. E cond. 1; §5.3; Figs. 29, 31 |
| 4D vacuum focusing, `Ξ ≥ 0`, area bound | (B) 4D vacuum GR | (3.26c), (3.27), (5.26a)–(5.26d) |
| Boost generator `K̂ = Â/8πG_N`, weight `e^{−Â/4G_Nħ}` | (B) Einstein–Hilbert corner symplectic structure | (5.27)–(5.28b), (5.35c) |
| Gaussian state `Ω_A`, pure extension `ω` | (C) representation | (4.9), §4.5, (4.27)–(4.28); fn 25 defers unitary equivalence across `ω`; §7.1 |
| Ordering of `ū*` | (C) | (5.4); §7.3: an ordering ambiguity "could affect which states we count in a causal diamond" |
| Self-adjointness of `ū*` on `K_A` | (C)/(D) | App. C.2, fn 22, §7.2 |
| One-loop two-point function, `⟨X⟩_{C_b} > 0` | (D) | (5.31)–(5.34), (5.41a)–(5.42b), App. D.2; App. F.3 at finite `G_N` |
| Existence of allowed clock readings | (D) all orders in `ħ`, heuristic at finite `ħ` | (5.9)–(5.25), (C.16e), fn 23 |

The most CT-friendly input remains cut-independence. The decisive ones are (B), and (C) is
openly unsettled in v3 §7.

## 5. The light-ray clock and D&M timers

What fits: the duration reading `u*(y) = p_{ε,y}[u(1,y) − u(ε,y)]` (3.27; averaged `ū*` in (3.28)) does not depend on how
the affine parameter is scaled; `1[0,ℓ](ū*)` and its complement are orthogonal, so the halt bit
is sharp; the causal diamond with frame edge modes is the "spacetime region … as an additional
substrate" that D&M §6 anticipate.

Misfits, in order of weight:
1. **Not a running constructor.** One state of `H_ω` contains the whole null cone, and `ū*` (5.4)
   integrates the diamond's own area density and shear over it. There is no isolated substrate
   going `0 → R → 1` that can be put in parallel with another timer as D&M (8)–(9) require.
2. **Not isolated.** Spatial gluing is an entangling product with area and frame matching
   (§4.8), observables are frame-dressed (§3.5), and `H_ω` depends on `ω`.
3. **No static halt attribute.** By D&M footnote 3 a finite system has no strictly static
   attribute (Poincaré recurrence), so finite `d_D` rules out an exact timer *inside* `H_D`.
4. **Thresholds, not durations.** `P_D` ((5.6)–(5.7)) selects readings `≤ ℓ`, superpositions
   included (prose after (5.8)), not the exact halting duration of a class `C_ℓ`.

**L-NC1 in timer units (the defensible form).** *For a 4D vacuum causal-diamond substrate in the
semiclassical regime (5.31), whose clock reading is bounded by an external, approximate reference
timer of class `C_ℓ` (approximate in the sense of D&M footnote 3), there is a finite `N(C_ℓ)` such
that perfectly distinguishing more than `N(C_ℓ)` of its attributes is impossible.* Converting `ℓ` to Planck units for `s*`
needs `ℓ_P = √(G_Nħ)`, which comes from dynamics, not from timer equivalence classes.

## 6. Lean (`ConstructorTheory/NullCone.lean`)

| Name | What it says | Assumed in it |
| --- | --- | --- |
| `ClockedSubstrate.mem_shell_iff` | sublevel sets of `clock` are the shells | structure fields |
| `ClockedSubstrate.orth_of_distinguishes` | distinguishable ⇒ pairwise-orthogonal representatives | `Θq` |
| `NullConeDiamond.fd` | L-NC1 from finite-dimensional shells | `finiteDim` (the §5.3 conclusion) |
| `finite_of_eventually_pos` | eventually positive partial sums + cofinal `≤ 0` sums ⇒ finite index | the two hypotheses |
| `finite_of_gluing`, `finite_of_gluing_atTop` | the same from a finite positive limit, or from divergence to `+∞` | — |
| `GluedDiamond.finiteDim`, `GluedDiamond.fd` | L-NC1 with `finiteDim` **derived** from `glue_pos` and `cycles` (for `ℓ ≥ ℓ₀`; below `ℓ₀` by inclusion, fn 27) | `glue_pos`, `cycles`, a Hilbert basis per shell |
| `card_le_of_trace_bound` | weight ≥ `c` per unit vector and total ≤ `Z` ⇒ at most `Z/c` orthonormal vectors | the two bounds |
| `infShell_not_fd` | FD fails when every shell is ℓ²(ℕ) | — (stand-in, not JT) |

The 27 Nov sketch did not compile as written (it was checked only against verbatim copies in a
scratch file, without the `module` layout, and left proofs out). This file builds in the repo
(`lake build`, Lean v4.36.0), and `python3 harness/run_checks.py` reports 51/51 OK, all
on the standard three axioms. Requiring `glue_pos` and `cycles` for *every* `ℓ ≥ ℓ₀` presumes
arbitrarily large smooth diamonds (`R_c = ∞` in (5.31)).

## 7. Still open

1. A CT principle that does the work of focusing (§0). This is the real blocker.
2. Whether the closed-cut gluing postulate can be justified from the paper's own axioms, or must be
   added. v3 §7.3–7.4 leave related questions open (whether gluing and diffeomorphism invariance
   fix the quantization, and whether gluing imposes the bulk constraints).
3. A non-asymptotic bound on `Z_{D,1}`, which with S10 would give an explicit `N(ℓ)`. **Lead
   (ours, unchecked beyond the algebra):** App. D.3 gives `Tr(C†C) ≤ R(n)^{−1/(n−1)}` (D.47),
   assuming the replica ratio has a positive limit, and at one loop `R₂^reg ≥ 1/∫₀^{s*} ds e^s d(s)`
   (D.49). With (5.35c) this would give
   `d_D ≤ (e^{s*}/m_{b,D}) ∫₀^{s*} ds e^s d(s)`, and with (D.46c),
   `log d_D ≲ 2s* + O((s*Q*)^{3/4}) + log s* − log m_{b,D}`. It inherits the one-loop identification of `R(2)`,
   the positive-limit assumption of (D.47) and the unspecified constants of (D.46c).
4. Representation independence: whether the counts depend on `ω` (fn 25, §7.1) or on the clock
   ordering (§7.3).
5. Matter. v3 is vacuum gravity; nothing here bears on Marletto–Vedral witnesses or BMV rates.
6. Replace the ℓ²(ℕ) stand-in by the JT shells `L²([0,ℓ]) ⊗ H_φ` (2.13c) and the family
   (2.14a)–(2.14c).

## 8. v1 → v3 map for the 27 Nov note

| 27 Nov (v1) | v3 | Content |
| --- | --- | --- |
| (5.1)–(5.2) | (5.6)–(5.7) | `H_D`, `P_D` |
| (5.21a)–(5.21d) | (5.26a)–(5.26d) | focusing area bound |
| (5.26) | (5.31) | scale hierarchy |
| (5.39c) | (5.44c) | `d_D < ∞` |
| (5.40) | (5.45) | area decomposition of `H_D` |
| (5.50) | (5.55) | entropy |
| (5.64) | (5.69) | asymptotic count below `a s*` |
| fn 18 / fn 20 / fn 22 | fn 23 / fn 25 / fn 27 | heuristic step / choice of `ω` / shorter intervals |
| Fig. 28 | Fig. 29 | cut-independence |
| (4.29)–(4.31) | (4.52)–(4.54) | composition of amplitudes |

Unchanged: (3.26c), (3.27), (2.13c), (2.17b), (D.46c), (E.17).
