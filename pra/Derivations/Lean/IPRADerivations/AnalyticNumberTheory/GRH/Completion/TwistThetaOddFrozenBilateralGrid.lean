import IPRADerivations.Core.BinderTactics
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalBlockReflection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOddFrozenSpatialQuadrature

/-! Reorder the reflected half-grid and isolate its two endpoint
observations. The remaining bilateral grid uses identical left panels
on both halves. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOddFrozenBilateralGrid

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalBlockReflection (reflectedBody reflected_at reflected_blocks)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum sum_shift_first)
open GaussianRationalHorner (positive_product qadd qmul)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalRiemannRefinement (weight weight_bound)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr)
open MetricTactics (bounded_difference_same)
open QSumTactics (qsum_compile_sub qsum_read_sub)
open TwistThetaOddFrozenSpatialQuadrature (sampleAt subst_sampleAt cell cell_at data subst_data)
open TwistThetaSignedPeriodizedRows (reflectedIndex)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def sampleTerm (negative : Bool) : PTm 9 :=
  sampleAt negative (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) (var 0)

def rowBody (negative : Bool) : PTm 2 := Syn.subst (Matrix.vecCons (var 0) (pairVectorField 7 (var 1))) (sampleTerm negative)

theorem row_at (negative : Bool) (q h c d P j K x t : PTm n) : Γ ⊢[PRAAx]
    inst2 (rowBody negative) t (data q h c d P j K x) ≐ sampleAt negative q h c d P j K x t := by
  simpa [inst2, rowBody, data, sampleTerm, subst_sampleAt] using
    subst_pairVector_eq (Γ := Γ) (sampleTerm negative) t ![q,h,c,d,P,j,K,x]

/-- The original negative samples may be read in increasing magnitude
order, starting at one mesh width rather than zero. -/
theorem paired_sum (q h c d P j K x : PTm n) (hP : Γ ⊢[PRAAx] le one P) : Γ ⊢[PRAAx]
    sum TwistThetaOddFrozenSpatialQuadrature.body (P*K) (data q h c d P j K x) ≐
      qsub (sum (rowBody false) (P*K) (data q h c d P j K x))
        (sum (shiftBody (rowBody true)) (P*K) (data q h c d P j K x)) := by
  let z := data q h c d P j K x
  let f := rowBody false
  let g := rowBody true
  let r := reflectedBody g
  have summed := qsum_compile_sub (Γ := Γ) f r (P*K) z (pairT P z) (.eqRefl _) (.eqRefl _)
  refine (?_ : Γ ⊢[PRAAx] sum TwistThetaOddFrozenSpatialQuadrature.body (P*K) z ≐ _).eqTrans
    (summed.eqSymm.eqTrans (qsub_congr (.eqRefl _) (reflected_blocks g P K z hP)))
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [_live] using [z, Syn.shift, subst_pairT, subst_data, PTm.subst_mul]
  let sh (u : PTm n) := Syn.shift u
  let t : PTm (n+1) := var 0
  let zs := data (sh q) (sh h) (sh c) (sh d) (sh P) (sh j) (sh K) (sh x)
  let Δ := lt t (sh P*sh K) :: Γ.map Fm.shift
  have back := (reflected_at (Γ := Δ) g (sh P) t zs).eqTrans
    (row_at true (sh q) (sh h) (sh c) (sh d) (sh P) (sh j) (sh K) (sh x) (reflectedIndex (sh P) t))
  have read := qsum_read_sub f r t zs (pairT (sh P) zs)
    (row_at false (sh q) (sh h) (sh c) (sh d) (sh P) (sh j) (sh K) (sh x) t) back
  exact (cell_at (sh q) (sh h) (sh c) (sh d) (sh P) (sh j) (sh K) (sh x) t).eqTrans read.eqSymm

private theorem shifted_endpoints (f : PTm 2) (N x : PTm n) : Γ ⊢[PRAAx]
    qsub (sum f N x) (sum (shiftBody f) N x) ≐ qsub (inst2 f zero x) (inst2 f N x) := by
  have e := (sum_shift_first (Γ := Γ) f N x).eqSymm.eqTrans (GaussianRationalFiniteSum.sum_succ f N x)
  ipra_gauss_eq with [e]

/-- The unweighted bilateral sums differ by exactly the omitted and
included negative endpoint observations. -/
theorem bilateral_endpoints (q h c d P j K x : PTm n) (hP : Γ ⊢[PRAAx] le one P) : Γ ⊢[PRAAx]
    qsub (sum TwistThetaOddFrozenSpatialQuadrature.body (P*K) (data q h c d P j K x))
      (qsub (sum (rowBody false) (P*K) (data q h c d P j K x)) (sum (rowBody true) (P*K) (data q h c d P j K x))) ≐
      qsub (sampleAt true q h c d P j K x zero) (sampleAt true q h c d P j K x (P*K)) := by
  let z := data q h c d P j K x
  let L := sum (rowBody false) (P*K) z
  let R := sum (rowBody true) (P*K) z
  let S := sum (shiftBody (rowBody true)) (P*K) z
  have swap : Γ ⊢[PRAAx] qsub (qsub L S) (qsub L R) ≐ qsub R S := by ipra_gauss_eq
  exact (qsub_congr (paired_sum q h c d P j K x hP) (.eqRefl _)).eqTrans
    (swap.eqTrans ((shifted_endpoints (rowBody true) (P*K) z).eqTrans
      (qsub_congr (row_at true q h c d P j K x zero) (row_at true q h c d P j K x (P*K)))))

/-- Switching both halves to left sampling incurs only one mesh cell's
weight times the two endpoint bounds. -/
theorem bilateral_grid_error (q h c d P j K x A B : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (far : Γ ⊢[PRAAx] bounded (sampleAt true q h c d P j K x (P*K)) A one)
    (zeroEnd : Γ ⊢[PRAAx] bounded (sampleAt true q h c d P j K x zero) B one) :
    let m := weight one one P
    let z := data q h c d P j K x
    let N := P*K
    Γ ⊢[PRAAx] distanceBounded (qmul m (sum TwistThetaOddFrozenSpatialQuadrature.body N z))
      (qmul m (qsub (sum (rowBody false) N z) (sum (rowBody true) N z))) (B+A) P := by
  intro m z N
  have raw := GaussianRationalReciprocal.bound_congr (bilateral_endpoints q h c d P j K x hP).eqSymm
    (.eqRefl _) (.eqRefl _) (bounded_difference_same (le_refl one) zeroEnd far)
  exact distance_congr (.eqRefl _) (.eqRefl _) (one_mul (B+A)) (by ipra_ring)
    (distance_mul_left (positive_product _ _ (le_refl one) hP) (le_refl one)
      (weight_bound one one P (le_refl one) hP) raw)

#print axioms bilateral_endpoints
#print axioms bilateral_grid_error

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOddFrozenBilateralGrid
