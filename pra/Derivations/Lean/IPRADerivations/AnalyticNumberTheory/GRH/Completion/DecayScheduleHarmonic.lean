import IPRADerivations.AnalyticNumberTheory.GRH.Completion.EndpointDecayHarmonic
import IPRADerivations.Foundations.PowerTactics

/-!
# The harmonic mass is logarithmic in the cutoff alone, and the grid budget it pays

`EndpointDecayHarmonic.harmonic_mass_le` bounds the harmonic mass by `2·(k + 5)·S` under `M·N ≤ 2^k`
(`M` the mesh, `N` the source cutoff, `S = sourceMass = N!·F`, `F = Hz!`): it bounds
`logNum M F N = S_harm(M·N, F) − S_harm(M, F)` by `S_harm(M·N, F)` and so pays `log M`. In the schedules the
mesh is `M = 4·2^p` with `p = headPrecision r b`, and `p` is exponential in `r ≥ bl E`
(`DecayScheduleCircular`), so that bound cannot be made smaller than `E`. The difference itself is
`≈ F·log N`: the `log M` cancels. This module proves the bound in `N` alone and the grid budget it gives.

* `monus_le_of_le_add`: `a ≤ b + c → a ∸ b ≤ c`.
* `log_num_le_cutoff`: `N ≤ 2^k → logNum M F N ≤ k·F` (`HarmonicUpper.scaled_dyadic_bounds`:
  `S_harm(M·2^k, F) ≤ S_harm(M, F) + k·F`).
* `harmonic_mass_le_cutoff`: with the horizon conditions of `harmonic_mangoldt_le` and `N ≤ 2^k`,
  `harmonicMass ≤ 2·(k + 4)·S`; no condition on the mesh beyond `1 ≤ M`.
* `decay_error_small_cutoff`: with a grid budget `G ≤ S` and
  `c·(2(k+4)·12B + 1)·2^e ≤ E`, `c·decayError·2^e ≤ S·E`.
* `mass_le_harmonic`: `mass ≤ N·harmonicMass` (each row weight `m ≤ N`).
* `gridLevel E N k C = bl(E·(N·2(k+4))·C)` and `grid_paid_of_level`: if the grid clock is at least
  `gridLevel E N k (primitiveCost + cost)`, then `E·mass·(primitiveCost + cost) ≤ S·nodeDen`, the hypothesis
  `gridPaid` of `EndpointDecayQuadrature.finite_strict_right_dirichlet_decay` at the budget `G = S`.

Not proved here: nothing beyond the displayed hypotheses. The grid level depends on `E`, `N`, `k` and the costs
only, not on the precision `p`; the condition `2·gridClock ≤ p` of `ready` is met in `DecayScheduleSmall` by
adding `2·gridLevel` to the requested precision.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.DecayScheduleHarmonic

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (wt S_mono)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicLambda (Sw)
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialReference (unit_monotone)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeDen)
open PrimeRemainderGeometricHinge (arithmeticCoefficient)
open PrimeRemainderHarmonicBound (logNum harmonic_mangoldt_le)
open PrimeRemainderMellinPrimePrimitive (massBody mass mass_at)
open PrimeRemainderMellinPrimeRows (sourceMass)
open SignedGammaWindowSelection.Grid (scalarAt)
open EndpointDecayQuadrature (harmonicBody harmonicMass harmonic_at decayError)
open EndpointDecayHarmonic (harmonic_le_sw)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `a ≤ b + c → a ∸ b ≤ c`. -/
theorem monus_le_of_le_add {a b c : PTm n} (h : Γ ⊢[PRAAx] le a (b+c)) : Γ ⊢[PRAAx] le (monus a b) c := by
  refine .orE (le_total a b) ?_ ?_
  · exact le_congr (Prf.hyp0 : (le a b :: Γ) ⊢[PRAAx] monus a b ≐ zero).eqSymm (.eqRefl _) (zero_le _)
  · have e : (le b a :: Γ) ⊢[PRAAx] a ≐ b+monus a b := eq_add_of_le Prf.hyp0
    have h' : (le b a :: Γ) ⊢[PRAAx] le a (b+c) := h.wk
    ipra_le! with [h', e]

/-- **The log numerator in the cutoff alone.** `N ≤ 2^k → S_harm(M·N, F) − S_harm(M, F) ≤ k·F`. -/
theorem log_num_le_cutoff (M F N k : PTm n) (hk : Γ ⊢[PRAAx] le N (pw two k)) :
    Γ ⊢[PRAAx] le (logNum M F N) (k*F) := by
  have s1 : Γ ⊢[PRAAx] le (S (M*N) F) (S (M*pw two k) F) := S_mono F (mul_le_mul_left M hk)
  have s2 : Γ ⊢[PRAAx] le (S (M*pw two k) F) (S M F+k*F) := (HarmonicUpper.scaled_dyadic_bounds M F k).andE₁
  exact monus_le_of_le_add (le_trans s1 s2)

/-- **The harmonic mass is logarithmic in the cutoff.** With the horizon conditions of
`harmonic_mangoldt_le` and `N ≤ 2^k`, `harmonicMass ≤ 2·(k + 4)·S`. -/
theorem harmonic_mass_le_cutoff (g : Grid) (k x : PTm n)
    (hN : Γ ⊢[PRAAx] le one (scalarAt g.source.cutoff x))
    (hM : Γ ⊢[PRAAx] le one (scalarAt g.source.mesh x))
    (hL : Γ ⊢[PRAAx] le (scalarAt g.source.mesh x*scalarAt g.source.cutoff x) (scalarAt g.source.horizon x))
    (hCheb : Γ ⊢[PRAAx] le (scalarAt g.source.mesh x*pw two (two*(two*scalarAt g.source.cutoff x)))
      (scalarAt g.source.horizon x))
    (hk : Γ ⊢[PRAAx] le (scalarAt g.source.cutoff x) (pw two k)) :
    Γ ⊢[PRAAx] le (harmonicMass g x) ((two*(k+num 4))*sourceMass g.source x) := by
  let N := scalarAt g.source.cutoff x
  let M := scalarAt g.source.mesh x
  let Hz := scalarAt g.source.horizon x
  let F := fact Hz
  show Γ ⊢[PRAAx] le (harmonicMass g x) ((two*(k+num 4))*(fact N*F))
  have h1 : Γ ⊢[PRAAx] le (harmonicMass g x) (two*Sw wt N (pairT M F)) := harmonic_le_sw g x
  have h2 : Γ ⊢[PRAAx] le (Sw wt N (pairT M F)) (fact N*(logNum M F N+num 4*F)) :=
    harmonic_mangoldt_le N M Hz hN hM hL hCheb
  have h3 : Γ ⊢[PRAAx] le (logNum M F N) (k*F) := log_num_le_cutoff M F N k hk
  have h4 : Γ ⊢[PRAAx] le (two*(fact N*(logNum M F N+num 4*F))) (two*(fact N*(k*F+num 4*F))) :=
    mul_le_mul_left two (mul_le_mul_left (fact N) (add_le_add_right (num 4*F) h3))
  exact le_trans h1 (le_trans (mul_le_mul_left two h2) (le_congr (.eqRefl _) (by ipra_ring) h4))

/-- **The decayed quadrature error is small for large `E`, in the cutoff alone.** If
`c·(2(k+4)·12B + 1)·2^e ≤ E` and `N ≤ 2^k`, then `c·decayError·2^e ≤ S·E`. -/
theorem decay_error_small_cutoff (g : Grid) (BM : PTm 1) (k G c e E x : PTm n)
    (hN : Γ ⊢[PRAAx] le one (scalarAt g.source.cutoff x))
    (hM : Γ ⊢[PRAAx] le one (scalarAt g.source.mesh x))
    (hL : Γ ⊢[PRAAx] le (scalarAt g.source.mesh x*scalarAt g.source.cutoff x) (scalarAt g.source.horizon x))
    (hCheb : Γ ⊢[PRAAx] le (scalarAt g.source.mesh x*pw two (two*(two*scalarAt g.source.cutoff x)))
      (scalarAt g.source.horizon x))
    (hk : Γ ⊢[PRAAx] le (scalarAt g.source.cutoff x) (pw two k))
    (hG : Γ ⊢[PRAAx] le G (sourceMass g.source x))
    (hE : Γ ⊢[PRAAx] le ((c*((two*(k+num 4))*((num 12)*scalarAt BM x)+one))*unit e) E) :
    Γ ⊢[PRAAx] le ((c*decayError g BM G x)*unit e) (sourceMass g.source x*E) := by
  let Sm := sourceMass g.source x
  let C := (num 12)*scalarAt BM x
  let u := unit e
  have hH : Γ ⊢[PRAAx] le (harmonicMass g x) ((two*(k+num 4))*Sm) := harmonic_mass_le_cutoff g k x hN hM hL hCheb hk
  have hD : Γ ⊢[PRAAx] le (decayError g BM G x) (((two*(k+num 4))*C+one)*Sm) := by
    have sum : Γ ⊢[PRAAx] le (harmonicMass g x*C+G) (((two*(k+num 4))*Sm)*C+Sm) := add_le_add₂ (mul_le_mul_right C hH) hG
    show Γ ⊢[PRAAx] le (harmonicMass g x*C+G) (((two*(k+num 4))*C+one)*Sm)
    exact le_congr (.eqRefl _) (by ipra_ring) sum
  have hE' : Γ ⊢[PRAAx] le ((c*((two*(k+num 4))*C+one))*u) E := hE
  have step : Γ ⊢[PRAAx] le ((c*decayError g BM G x)*u) ((c*(((two*(k+num 4))*C+one)*Sm))*u) :=
    mul_le_mul_right u (mul_le_mul_left c hD)
  exact le_trans step (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right Sm hE'))

/-- **The mass is at most the cutoff times the harmonic mass.** Each row weight `m = j + 1` is at most `N`. -/
theorem mass_le_harmonic (g : Grid) (x : PTm n) :
    Γ ⊢[PRAAx] le (mass g x) (scalarAt g.source.cutoff x*harmonicMass g x) := by
  let N := scalarAt g.source.cutoff x
  have rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (Syn.shift one*inst2 (massBody g) (var 0) (Syn.shift x))
        (Syn.shift N*inst2 (harmonicBody g) (var 0) (Syn.shift x) +
          Syn.shift zero*inst2 (harmonicBody g) (var 0) (Syn.shift x))) := by
    refine .allI (.impI ?_)
    have hj : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx] le (succ (var 0)) (Syn.shift N) := Prf.hyp0
    have r := mul_le_mul_right (inst2 (arithmeticCoefficient g.source) (succ (var 0)) (Syn.shift x)) hj
    rw [mass_at, harmonic_at, show Syn.shift (one : PTm n) = one by simp [Syn.shift],
      show Syn.shift (zero : PTm n) = zero by simp [Syn.shift]]
    exact le_congr (by ipra_ring) (by ipra_ring) r
  have summed := sum_scaled_le_weighted_pair (massBody g) (harmonicBody g) (harmonicBody g)
    one N zero x x x N rows
  have e : Γ ⊢[PRAAx] N*ap2 (sumF (harmonicBody g)) N x+zero*ap2 (sumF (harmonicBody g)) N x ≐
      N*ap2 (sumF (harmonicBody g)) N x := by ipra_ring
  exact le_congr (one_mul _) e summed

/-- The grid level: the bit length of `E·(N·2(k+4))·C`, `C` the cost of the quadrature. -/
def gridLevel (E N k C : PTm n) : PTm n := binaryLength (E*((N*(two*(k+num 4)))*C))

/-- **The grid budget at `G = S`.** If the grid clock is at least the grid level, then
`E·mass·C ≤ S·nodeDen`. -/
theorem grid_paid_of_level (g : Grid) (k E C x : PTm n)
    (hN : Γ ⊢[PRAAx] le one (scalarAt g.source.cutoff x))
    (hM : Γ ⊢[PRAAx] le one (scalarAt g.source.mesh x))
    (hL : Γ ⊢[PRAAx] le (scalarAt g.source.mesh x*scalarAt g.source.cutoff x) (scalarAt g.source.horizon x))
    (hCheb : Γ ⊢[PRAAx] le (scalarAt g.source.mesh x*pw two (two*(two*scalarAt g.source.cutoff x)))
      (scalarAt g.source.horizon x))
    (hk : Γ ⊢[PRAAx] le (scalarAt g.source.cutoff x) (pw two k))
    (hv : Γ ⊢[PRAAx] le (gridLevel E (scalarAt g.source.cutoff x) k C) (scalarAt g.gridClock x)) :
    Γ ⊢[PRAAx] le (E*(mass g x*C)) (sourceMass g.source x*nodeDen g x) := by
  let N := scalarAt g.source.cutoff x
  let Sm := sourceMass g.source x
  let L := two*(k+num 4)
  have hH : Γ ⊢[PRAAx] le (harmonicMass g x) (L*Sm) := harmonic_mass_le_cutoff g k x hN hM hL hCheb hk
  have hm : Γ ⊢[PRAAx] le (mass g x) (N*(L*Sm)) := le_trans (mass_le_harmonic g x) (mul_le_mul_left N hH)
  have h1 : Γ ⊢[PRAAx] le (E*(mass g x*C)) (E*((N*(L*Sm))*C)) := mul_le_mul_left E (mul_le_mul_right C hm)
  have clock : Γ ⊢[PRAAx] le (E*((N*L)*C)) (nodeDen g x) :=
    le_trans (binary_length_correct _).andE₁ (unit_monotone hv)
  have h2 : Γ ⊢[PRAAx] le (Sm*(E*((N*L)*C))) (Sm*nodeDen g x) := mul_le_mul_left Sm clock
  exact le_trans h1 (le_congr (by ipra_ring) (.eqRefl _) h2)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.DecayScheduleHarmonic
