import IPRADerivations.AnalyticNumberTheory.GRH.Completion.EndpointDecayQuadrature
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicUpper

/-!
# The harmonic mass of a source is logarithmic

`EndpointDecayQuadrature.finite_strict_right_dirichlet_decay` has the error numerator
`decayError = harmonicMass·12B + G` over `S·E`, with `harmonicMass g x = Σ_{j<N} c(j+1)`,
`c(m) = twistedResidue(d, q, m)·Λ_w(m; M, F)·⌊N!/m⌋` (`N` the cutoff, `M` the mesh, `F = Hz!` the factorial of the
horizon) and `S = sourceMass = N!·F`. This module bounds `harmonicMass/S` by a program of the mesh and the
cutoff:

* `coefficient_at`: the coefficient at `(i, x)` in closed form.
* `harmonic_row`: `c(j+1) ≤ 2·Λ_w(j+1)·⌊N!/(j+1)⌋` (the twist factor is at most two).
* `harmonic_le_sw`: `harmonicMass ≤ 2·Sw(N)`, `Sw(N) = Σ_{m ≤ N} Λ_w(m)·⌊N!/m⌋` (`HarmonicLambda.Sw`).
* `harmonic_mass_le`: if `1 ≤ N`, `1 ≤ M`, `M·N ≤ Hz`, `M·16^N ≤ Hz` and `M·N ≤ 2^k`, then
  `harmonicMass ≤ 2·(k + 5)·S` (by `PrimeRemainderHarmonicBound.harmonic_mangoldt_le`, `Sw ≤ N!·(logNum + 4F)`, and
  `logNum ≤ S_harm(M·N) ≤ (k+1)·F`, `HarmonicUpper.harmonic_upper`).
* `decay_error_le`, `decay_error_small`: with a grid budget `G ≤ S`,
  `decayError ≤ (24·B·(k+5) + 1)·S`, so `c·(24·B·(k+5) + 1)·2^e ≤ E` gives `c·decayError·2^e ≤ S·E`: the
  hypothesis `hEm` of `TwistScheduleSmall` / `MellinCostSmall` in its `S·E` form (`h₁` there), with
  `c = count q + 1`, at the decayed error.

Since `k` can be `bl(M·N)` and the source cutoff only needs `E^W ≤ N` (`N = E^W` is allowed), the condition on `E` is
`E ≥ (count q + 1)·2^e·(24B·(bl(M) + W·bl(E) + 5) + 1)` (as `bl(M·E^W) ≤ bl(M) + W·bl(E)`), which holds for all large `E` when `M` is fixed; this is
the point of the module, in contrast to `TwistGridObstruction` (where the error was of size `N ≥ E^W`).

Not proved here: nothing beyond the displayed hypotheses. In the schedules the mesh is
`M = 4·2^p` with `p = headPrecision r b` and `r` depending on `E`, so `bl(M) ≈ p`: that `E` can be chosen above
`(count q + 1)·2^e·(24B·(p(E) + W·bl(E) + 8) + 1)` (with `bl(M) ≤ p + 3`) depends on the growth of `p` in `E`, which is not analyzed here.
The horizon condition `M·16^N ≤ Hz` (from `harmonic_mangoldt_le`) is stronger than the `M·E^W ≤ Hz` of the
schedules; the horizon has only lower bounds there.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.EndpointDecayHarmonic

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (wt S_mono)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicLambda (AB Sw)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (Lam)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderGeometricHinge (arithmeticCoefficient)
open PrimeRemainderHarmonicBound (SmoothingData twistedResidue twisted_residue_le_two logNum harmonic_mangoldt_le)
open PrimeRemainderMellinPrimeRows (sourceMass)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open EndpointDecayQuadrature (harmonicBody harmonicMass harmonic_at decayError)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The arithmetic coefficient at the index `i` and the input `x`. -/
theorem coefficient_at (s : SmoothingData) (i x : PTm n) :
    inst2 (arithmeticCoefficient s) i x =
      twistedResidue (scalarAt s.twist x) (scalarAt s.modulus x) i*
        Lam wt i (pairT (scalarAt s.mesh x) (fact (scalarAt s.horizon x)))*quo (fact (scalarAt s.cutoff x)) i := by
  change Syn.subst ![i, x] (arithmeticCoefficient s) = _
  simp only [arithmeticCoefficient, twistedResidue, subst_inst2, scalarAt,
    PTm.subst_mul, PTm.subst_monus, PTm.subst_add, subst_ap2, subst_eqb, subst_pairT,
    Syn.subst_var, Syn.subst_subst, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one]

/-- **One harmonic row.** `c(j+1) ≤ 2·Λ_w(j+1)·⌊N!/(j+1)⌋`. -/
theorem harmonic_row (g : Grid) (j x : PTm n) :
    Γ ⊢[PRAAx] le (inst2 (harmonicBody g) j x)
      (two*inst2 (AB wt) (succ j) (pairT (scalarAt g.source.cutoff x)
        (pairT (scalarAt g.source.mesh x) (fact (scalarAt g.source.horizon x))))) := by
  rw [harmonic_at, coefficient_at]
  exact le_congr (mul_assoc _ _ _).eqSymm
    (congrMul (.eqRefl two) (HarmonicLambda.AB_at wt (succ j) (scalarAt g.source.cutoff x)
      (pairT (scalarAt g.source.mesh x) (fact (scalarAt g.source.horizon x))))).eqSymm
    (mul_le_mul_right _ (twisted_residue_le_two (scalarAt g.source.twist x) (scalarAt g.source.modulus x) (succ j)))

/-- **The harmonic mass is at most twice the harmonic Mangoldt sum.** -/
theorem harmonic_le_sw (g : Grid) (x : PTm n) :
    Γ ⊢[PRAAx] le (harmonicMass g x) (two*Sw wt (scalarAt g.source.cutoff x)
      (pairT (scalarAt g.source.mesh x) (fact (scalarAt g.source.horizon x)))) := by
  let N := scalarAt g.source.cutoff x
  let y := pairT N (pairT (scalarAt g.source.mesh x) (fact (scalarAt g.source.horizon x)))
  refine le_trans (le_congr (one_mul _) ?_ (sum_scaled_le_weighted_pair (harmonicBody g)
      (shiftBody (AB wt)) (shiftBody (AB wt)) one two zero x y y N ?_))
    (mul_le_mul_left two (le_congr (.eqRefl _) (sum_shift (AB wt) N y).eqSymm (le_add_left _ _)))
  · ipra_ring
  · ipra_enter [_h] using [y, N, subst_pairT, subst_scalarAt, one, two]
    rw [inst2_shiftBody]
    have r : lt (var 0) (scalarAt g.source.cutoff (Syn.shift x)) :: Γ.map Fm.shift ⊢[PRAAx] _ :=
      harmonic_row g (var 0) (Syn.shift x)
    simp only [Syn.shift, two, one, fact] at r
    ipra_le! with [r]

/-- **The harmonic mass is logarithmic.** With `M·N ≤ 2^k` and the horizon conditions of
`harmonic_mangoldt_le`, `harmonicMass ≤ 2·(k + 5)·S`. -/
theorem harmonic_mass_le (g : Grid) (k x : PTm n)
    (hN : Γ ⊢[PRAAx] le one (scalarAt g.source.cutoff x))
    (hM : Γ ⊢[PRAAx] le one (scalarAt g.source.mesh x))
    (hL : Γ ⊢[PRAAx] le (scalarAt g.source.mesh x*scalarAt g.source.cutoff x) (scalarAt g.source.horizon x))
    (hCheb : Γ ⊢[PRAAx] le (scalarAt g.source.mesh x*pw two (two*(two*scalarAt g.source.cutoff x)))
      (scalarAt g.source.horizon x))
    (hk : Γ ⊢[PRAAx] le (scalarAt g.source.mesh x*scalarAt g.source.cutoff x) (pw two k)) :
    Γ ⊢[PRAAx] le (harmonicMass g x) ((two*(succ k+num 4))*sourceMass g.source x) := by
  let N := scalarAt g.source.cutoff x
  let M := scalarAt g.source.mesh x
  let Hz := scalarAt g.source.horizon x
  let F := fact Hz
  refine le_trans (harmonic_le_sw g x) (le_trans (mul_le_mul_left two (harmonic_mangoldt_le N M Hz hN hM hL hCheb)) ?_)
  have h3 : Γ ⊢[PRAAx] le (logNum M F N) (succ k*F) :=
    le_trans (Common.monus_le_self _ _) (le_trans (S_mono F hk) (HarmonicUpper.harmonic_upper k F))
  dsimp only [N, M, Hz, F] at h3 ⊢; unfold sourceMass
  ipra_le! with [mul_le_mul_left (two*fact (scalarAt g.source.cutoff x)) h3]

/-- **The decayed quadrature error is a bounded multiple of the source mass.** -/
theorem decay_error_le (g : Grid) (BM : PTm 1) (k G x : PTm n)
    (hN : Γ ⊢[PRAAx] le one (scalarAt g.source.cutoff x))
    (hM : Γ ⊢[PRAAx] le one (scalarAt g.source.mesh x))
    (hL : Γ ⊢[PRAAx] le (scalarAt g.source.mesh x*scalarAt g.source.cutoff x) (scalarAt g.source.horizon x))
    (hCheb : Γ ⊢[PRAAx] le (scalarAt g.source.mesh x*pw two (two*(two*scalarAt g.source.cutoff x)))
      (scalarAt g.source.horizon x))
    (hk : Γ ⊢[PRAAx] le (scalarAt g.source.mesh x*scalarAt g.source.cutoff x) (pw two k))
    (hG : Γ ⊢[PRAAx] le G (sourceMass g.source x)) :
    Γ ⊢[PRAAx] le (decayError g BM G x)
      (((two*(succ k+num 4))*((num 12)*scalarAt BM x)+one)*sourceMass g.source x) := by
  unfold decayError
  ipra_le! with [mul_le_mul_right ((num 12)*scalarAt BM x) (harmonic_mass_le g k x hN hM hL hCheb hk), hG]

/-- **The decayed quadrature error is small for large `E`.** If
`c·(2(k+5)·12B + 1)·2^e ≤ E`, then `c·decayError·2^e ≤ S·E`: the error is at most `2^{-e}` after
normalization by the source mass. -/
theorem decay_error_small (g : Grid) (BM : PTm 1) (k G c e E x : PTm n)
    (hN : Γ ⊢[PRAAx] le one (scalarAt g.source.cutoff x))
    (hM : Γ ⊢[PRAAx] le one (scalarAt g.source.mesh x))
    (hL : Γ ⊢[PRAAx] le (scalarAt g.source.mesh x*scalarAt g.source.cutoff x) (scalarAt g.source.horizon x))
    (hCheb : Γ ⊢[PRAAx] le (scalarAt g.source.mesh x*pw two (two*(two*scalarAt g.source.cutoff x)))
      (scalarAt g.source.horizon x))
    (hk : Γ ⊢[PRAAx] le (scalarAt g.source.mesh x*scalarAt g.source.cutoff x) (pw two k))
    (hG : Γ ⊢[PRAAx] le G (sourceMass g.source x))
    (hE : Γ ⊢[PRAAx] le ((c*((two*(succ k+num 4))*((num 12)*scalarAt BM x)+one))*
      GaussianCoefficientNameBounds.unit e) E) :
    Γ ⊢[PRAAx] le ((c*decayError g BM G x)*GaussianCoefficientNameBounds.unit e) (sourceMass g.source x*E) := by
  refine le_trans (mul_le_mul_right _ (mul_le_mul_left c (decay_error_le g BM k G x hN hM hL hCheb hk hG))) ?_
  ipra_le! with [mul_le_mul_right (sourceMass g.source x) hE]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.EndpointDecayHarmonic
