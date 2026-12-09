import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistScheduleSmall
import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Moduli.PsiModulus

/-!
# The lower bound `E ≥ quadratureError·2^e` empties the source

`MellinCostSmall.mellin_against_class_sum_small` and `TwistScheduleSmall.mellin_against_twisted_small`
pay the error of the prime Mellin quadrature (`PrimeRemainderMellinFiniteDirichlet.finite_strict_right_dirichlet`)
with a hypothesis `quadratureError g BM q x·2^e ≤ E`, where

  `quadratureError g BM q x = (count q + 1)·mass g x·(8·B + 1)`,
  `mass g x = Σ_{j < N} (j+1)·c(j+1)`,   `N` the cutoff of the source,
  `c(m) = twistedResidue(d, q, m)·Λ_w(m)·⌊N!/m⌋` (`PrimeRemainderGeometricHinge.arithmeticCoefficient`).

`mass` reads only the source of `g` (twist, modulus, cutoff, mesh, horizon) and the parameter `x`: it does not
depend on the fineness of the grid (`gridClock`, `offset`, …). But the matching hypothesis `hT` asks the
source cutoff to be at least the Mellin cutoff, `E^W ≤ N`, so `mass` cannot be fixed before `E`. Moreover,
`(j+1)·⌊N!/(j+1)⌋ = N!` for `j < N`, so `mass` is the multiple `N!·Σ_{m ≤ N} twistedResidue(d,q,m)·Λ_w(m)`
of `N! ≥ N ≥ E^W ≥ E`. Results:

* `mass_row`, `mass_factorial`: `mass g x = N!·Σ_{j<N} w(j+1)`, `w = rowWeight` the coefficient without its
  factorial quotient, `w(m) = twistedResidue(d, q, m)·Λ_w(m)`.
* `quadrature_error_forces_empty`: if `1 ≤ W`, `1 ≤ e`, `E^W ≤ N` and
  `quadratureError g BM q x·2^e ≤ E`, then `mass g x = 0`.
* `row_weights_vanish`: under the same hypotheses `w(j+1) = 0` for every `j < N`: no index `m ≤ N`
  has `twistedResidue(d, q, m)·Λ_w(m) ≠ 0`; every prime row of the source below its cutoff is zero.
* `twisted_small_forces_empty`: the hypotheses `hb`, `hWb`, `hEm`, `hT` of
  `mellin_against_twisted_small` already force `mass g x = 0` (the same holds for
  `mellin_against_class_sum_small`, whose `hEm` is the instance `e = m + 2`).

Consequently no grid and source chosen after `E` can satisfy `hEm` together with `hT` unless the source has no
prime row at all below its cutoff, in which case the quadrature `Q_d` is the empty sum and the conclusion of
`mellin_against_twisted_small` claims that `I·(Σ_o −P_o'/P_o(s) + principalName − Σ_o −P_{e_o}'/P_{e_o}(s))`
itself is within `2^{-m}` of `0`. The obstruction is not in `gridPaid`: the grid clock can be chosen after the
source. It is in the error of `finite_strict_right_dirichlet` itself, whose normalized size
`(count q + 1)·(mass/sourceMass)·(8B + 1)/E` is about `(8B + 1)·N/E ≥ (8B + 1)·E^{W−1}` (with
`count q + 1 = φ(q)` and `mass/sourceMass ≈ Σ_{m ≤ N, m ≡ 1 (q)} Λ(m)·(1 − χ_d(m)) ≈ N/φ(q)`): each row's
upper endpoint is bounded by `8B/E` (`original_endpoint_decay`) with no decay in the row index, and the bound
is summed over all `N ≥ E^W` rows.

Not proved here: nothing is assumed beyond the displayed hypotheses. The heuristic size `≈ (8B+1)·N/E` of the
normalized error (which would also rule out the weaker hypothesis `quadratureError·2^e ≤ sourceMass·E`) is a
statement about primes in progressions and is not derived.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistGridObstruction

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (wt)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (Lam)
open GaussianCoefficientNameBounds (unit)
open MellinBridgeClassSum (quadratureError)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderGeometricHinge (arithmeticCoefficient)
open PrimeRemainderHarmonicBound (SmoothingData twistedResidue)
open PrimeRemainderMellinPrimePrimitive (massBody mass mass_at)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The row weight `twistedResidue(d, q, m)·Λ_w(m)` of a source at the index `m`: the arithmetic
coefficient without its factorial quotient `⌊N!/m⌋`. -/
def rowWeight (s : SmoothingData) : PTm 2 :=
  twistedResidue (scalarAt s.twist (var 1)) (scalarAt s.modulus (var 1)) (var 0)*
    Lam wt (var 0) (pairT (scalarAt s.mesh (var 1)) (fact (scalarAt s.horizon (var 1))))

theorem coefficient_split (s : SmoothingData) :
    arithmeticCoefficient s = rowWeight s*quo (fact (scalarAt s.cutoff (var 1))) (var 0) := rfl

/-- One row of the mass below the cutoff is `N!` times the row weight. -/
theorem mass_row (g : Grid) (j x : PTm n) (hj : Γ ⊢[PRAAx] lt j (scalarAt g.source.cutoff x)) :
    Γ ⊢[PRAAx] inst2 (massBody g) j x ≐
      fact (scalarAt g.source.cutoff x)*inst2 (shiftBody (rowWeight g.source)) j x := by
  let N := scalarAt g.source.cutoff x
  let W := inst2 (rowWeight g.source) (succ j) x
  have read : inst2 (massBody g) j x = succ j*(W*quo (fact N) (succ j)) := by
    rw [mass_at, coefficient_split]; simp [inst2, N, W, PTm.subst_mul, subst_scalarAt]
  rw [read, inst2_shiftBody]
  exact (by ipra_ring : Γ ⊢[PRAAx] succ j*(W*quo (fact N) (succ j)) ≐ W*(succ j*quo (fact N) (succ j))).eqTrans
    ((congrMul (.eqRefl W) (GammaEulerMesh.factorial_quotient (succ j) N (Common.one_le_succ j) hj)).eqTrans
      (mul_comm W (fact N)))

/-- **The mass is a multiple of the factorial of the cutoff.** -/
theorem mass_factorial (g : Grid) (x : PTm n) :
    Γ ⊢[PRAAx] mass g x ≐ fact (scalarAt g.source.cutoff x)*
      ap2 (sumF (shiftBody (rowWeight g.source))) (scalarAt g.source.cutoff x) x := by
  refine LeanProofs.IPRA.sum_scale_bounded (massBody g) (shiftBody (rowWeight g.source)) _ _ x x ?_
  ipra_enter [hj] using [subst_scalarAt]
  exact mass_row g (var 0) _ hj

/-- **A quadrature error below `E` empties the source.** If the source cutoff is at least `E^W`
(`1 ≤ W`) and `quadratureError·2^e ≤ E` (`1 ≤ e`), then the mass is zero. -/
theorem quadrature_error_forces_empty (g : Grid) (BM : PTm 1) (q E W e x : PTm n)
    (hW : Γ ⊢[PRAAx] le one W) (he : Γ ⊢[PRAAx] le one e)
    (hT : Γ ⊢[PRAAx] le (pw E W) (scalarAt g.source.cutoff x))
    (hEm : Γ ⊢[PRAAx] le (quadratureError g BM q x*unit e) E) :
    Γ ⊢[PRAAx] mass g x ≐ zero := by
  let N := scalarAt g.source.cutoff x
  let K := ap2 (sumF (shiftBody (rowWeight g.source))) N x
  have hA : Γ ⊢[PRAAx] mass g x ≐ fact N*K := mass_factorial g x
  have h1 : Γ ⊢[PRAAx] le (mass g x*two) (quadratureError g BM q x*unit e) := by
    unfold quadratureError unit; ipra_le! with [mul_le_mul_left (mass g x) (le_base_pw (a := two) he)]
  have h5 : Γ ⊢[PRAAx] le (fact N*(K*two)) (fact N*one) :=
    le_congr ((congrMul hA (.eqRefl two)).eqTrans (by ipra_ring)) (Common.mul_one_right (fact N)).eqSymm
      (le_trans h1 (le_trans hEm (le_trans (le_base_pw hW) (le_trans hT (PsiModulus.le_fact N)))))
  have h6 : Γ ⊢[PRAAx] le (K*two) one := Common.mul_cancel_le (GammaEulerMesh.factorial_positive N) h5
  have hK : Γ ⊢[PRAAx] K ≐ zero := by
    refine .orE (lt_or_le zero K) (not_succ_le_self one _ ?_) ((monus_zero K).eqSymm.eqTrans Prf.hyp0)
    ipra_le! with [mul_le_mul_right two (Prf.hyp0 : lt zero K :: Γ ⊢[PRAAx] lt zero K), h6.wk]
  exact hA.eqTrans ((congrMul (.eqRefl _) hK).eqTrans (mul_zero _))

/-- **Every row weight below the cutoff vanishes** under the hypotheses of
`quadrature_error_forces_empty`: `twistedResidue(d, q, m)·Λ_w(m) = 0` for every `m = j + 1 ≤ N`. -/
theorem row_weights_vanish (g : Grid) (BM : PTm 1) (q E W e x j : PTm n)
    (hW : Γ ⊢[PRAAx] le one W) (he : Γ ⊢[PRAAx] le one e)
    (hT : Γ ⊢[PRAAx] le (pw E W) (scalarAt g.source.cutoff x))
    (hEm : Γ ⊢[PRAAx] le (quadratureError g BM q x*unit e) E)
    (hj : Γ ⊢[PRAAx] lt j (scalarAt g.source.cutoff x)) :
    Γ ⊢[PRAAx] inst2 (rowWeight g.source) (succ j) x ≐ zero := by
  let N := scalarAt g.source.cutoff x
  let w := inst2 (rowWeight g.source) (succ j) x
  exact (monus_zero w).eqSymm.eqTrans (le_trans
    (le_congr (one_mul w) (.eqRefl _) (mul_le_mul_right w (GammaEulerMesh.factorial_positive N)))
    (le_congr ((mass_row g j x hj).eqTrans (congrMul (.eqRefl _) (by rw [inst2_shiftBody]; exact .eqRefl _)))
      (quadrature_error_forces_empty g BM q E W e x hW he hT hEm) (LeanProofs.IPRA.term_le_sum (massBody g) hj)))

/-- **The hypotheses of `mellin_against_twisted_small` force an empty source.** `hb`, `hWb`,
`hEm` and `hT` (with their names and shapes in `TwistScheduleSmall.mellin_against_twisted_small`; `hEt` is not needed) give
`mass g x = 0`. -/
theorem twisted_small_forces_empty (g : Grid) (BM : PTm 1) (q b E W x m : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hWb : Γ ⊢[PRAAx] le b W)
    (hEm : Γ ⊢[PRAAx] le (quadratureError g BM q x*unit (succ m+two)) E)
    (hT : Γ ⊢[PRAAx] le (pw E W) (scalarAt g.source.cutoff x)) :
    Γ ⊢[PRAAx] mass g x ≐ zero :=
  quadrature_error_forces_empty g BM q E W (succ m+two) x (le_trans hb hWb)
    (le_trans Common.one_le_two (le_add_left _ _)) hT hEm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistGridObstruction
