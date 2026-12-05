import IPRADerivations.Core.BinderTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderZerothPoleComparison
import IPRADerivations.Analysis.Beta.EulerProducts.GaussianEulerBetaPrimitivePascal
import IPRADerivations.Analysis.Geometry.GeometricBounds.GaussianRationalFiniteGeometric
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalInverseQuadraticAlgebra
import IPRADerivations.Analysis.RationalArithmetic.Directions.GaussianRationalTravelScaling

/-! The positive rational mean correction on the physical grid has an
explicit finite Taylor buffer. The neglected geometric term is bounded
at the same denominator as the local Euler polynomial tails. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderMeanCorrectionPolynomial

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_length sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr length)
open GaussianBivariatePowerExpansion (evaluate_power_sum powerSum)
open GaussianCoefficientNameBounds (bounded_radius_mono bounded_radius_mono_same)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_congr radius_multiply)
open GaussianEulerBetaPrimitivePascal (right_product_difference)
open GaussianEulerIncompleteFactorialDenominator (radius_add_same radius_rescale)
open GaussianNamedDifference (difference_distance)
open GaussianRationalHorner (evaluate positive_product qadd qmul qzero)
open GaussianRationalMetric (bounded distanceBounded qnegative qnegative_canonical qsub)
open GaussianRationalPowerAlgebra (power_product)
open GaussianRationalPowerExpansion (termBody term_body_at)
open GaussianRationalReciprocal (bound_congr bounded_negative bounded_power bounded_product_one
  bounded_product_one_left power powerF reciprocal)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_left qone qone_canonical qsub_congr qzero_add)
open GaussianRationalTravelScaling (diagonal_point)
open GaussianReciprocalHorner (qmul_associative)
open PrimeRemainderZerothPoleComparison (radius_reciprocal)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def slope (B g : PTm n) : PTm n := radiusPoint B (B+g)
def correction (C B g S j : PTm n) : PTm n :=
  qmul C (reciprocal (qadd qone (qadd (radiusPoint g B) (radiusPoint j S))))

private def coefficientData (L d K : PTm n) : PTm n := pairT L (pairT d K)

private def coefficientBody : PTm 2 :=
  qmul (fstT (var 1)) (power (fstT (sndT (var 1))) (monus (sndT (sndT (var 1))) (var 0)))

private def seriesBuffer (L d K : PTm n) : PTm n :=
  sequence coefficientBody (succ K) (coefficientData L d K)

def polynomial (C B g K : PTm n) : PTm n :=
  seriesBuffer (qmul C (slope B g)) (qsub qzero (slope B g)) K

ipra_subst coefficientData
ipra_subst seriesBuffer
ipra_subst slope
ipra_subst polynomial
ipra_subst correction

theorem polynomial_length (C B g K : PTm n) : Γ ⊢[PRAAx]
    length (polynomial C B g K) ≐ succ K := sequence_length _ _ _

private theorem coefficient_at (L d K i : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ K)) :
    Γ ⊢[PRAAx] GaussianBalancedRadiusSyntax.coefficient (seriesBuffer L d K) K i ≐
      qmul L (power d i) := by
  have hslot : Γ ⊢[PRAAx] lt (monus K i) (succ K) :=
    (succ_monus_succ _ _).eqTrans (Common.monus_le_self K i)
  refine (sequence_decode coefficientBody hslot).eqTrans ?_
  simp only [coefficientBody, coefficientData, inst2, GaussianRationalHorner.subst_qmul,
    GaussianRationalReciprocal.subst_power, PTm.subst_monus, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have tail := snd_pair (Γ := Γ) L (pairT d K)
  have de := (congrFst tail).eqTrans (fst_pair d K)
  have ke := (congrSnd tail).eqTrans (snd_pair d K)
  exact qmul_congr (fst_pair _ _) (congrAp2 powerF
    ((congrMonus ke (.eqRefl _)).eqTrans (Common.monus_monus_of_le ((succ_monus_succ _ _).eqSymm.eqTrans hi))) de)

private theorem slope_bounds (B g : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] bounded (slope B g) one one ⋏ bounded (qsub qzero (slope B g)) one one := by
  let v := slope B g
  have hG : Γ ⊢[PRAAx] le one (B+g) := le_trans hB (le_add_right B g)
  have hv : Γ ⊢[PRAAx] bounded v one one :=
    bounded_radius_mono v B (B+g) one one hG (le_refl one)
      (le_congr (Common.mul_one_right' B) (one_mul (B+g)).eqSymm (le_add_right B g)) (radius_bounded B (B+g) hG)
  have he : Γ ⊢[PRAAx] qsub qzero v ≐ qnegative v := qzero_add _ (qnegative_canonical v)
  exact .andI hv (bound_congr he.eqSymm (.eqRefl one) (.eqRefl one) (bounded_negative v one one (le_refl one) hv))

/-- The leading coefficient of the actual geometric correction buffer
has norm at most one at every polynomial order. -/
theorem leading_coefficient_bound (C B g K : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hC : Γ ⊢[PRAAx] bounded C one one) :
    Γ ⊢[PRAAx] bounded (entry (polynomial C B g K) zero) one one := by
  let v := slope B g
  let d := qsub qzero v
  let L := qmul C v
  have slopes := slope_bounds B g hB
  have first := bound_congr (.eqRefl L) (one_mul one) (.eqRefl one) (bounded_product_one hC slopes.andE₁)
  have unitPower := LeanProofs.IPRA.AnalyticNumberTheory.Order.pw_one_base (Γ := Γ) K
  have last := bound_congr (.eqRefl (power d K)) unitPower unitPower
    (bounded_power d one one K (le_refl one) slopes.andE₂)
  have readback := (entry_congr (.eqRefl (seriesBuffer L d K)) (monus_self (Γ := Γ) K).eqSymm).eqTrans
    (coefficient_at L d K K (le_refl (succ K)))
  exact bound_congr readback.eqSymm (one_mul one) (.eqRefl one) (bounded_product_one first last)

private theorem evaluate_series (L d K x : PTm n) : Γ ⊢[PRAAx]
    evaluate (seriesBuffer L d K) x ≐ qmul L (GaussianRationalFiniteGeometric.geometricSum (qmul d x) (succ K)) := by
  let body := GaussianRationalFiniteGeometric.body
  apply (evaluate_power_sum _ _ _ (sequence_length _ _ _)).eqTrans
  refine (GaussianRationalFiniteSum.sum_congr_bounded termBody (GaussianRationalFiniteSum.multiplyBody body)
    (succ K) (GaussianRationalPowerExpansion.data (seriesBuffer L d K) K x) (pairT L (qmul d x)) ?_).eqTrans
      (GaussianRationalFiniteSum.sum_multiply body L (succ K) (qmul d x))
  unfold GaussianRationalFiniteSum.termsEqual
  ipra_enter [hi]
  let j : PTm (n+1) := var 0
  let L' := Syn.shift L
  let d' := Syn.shift d
  let K' := Syn.shift K
  let x' := Syn.shift x
  have row := qmul_congr (coefficient_at L' d' K' j hi) (.eqRefl (power x' j))
  let Δ := lt j (succ K') :: Γ.map Fm.shift
  have combined := (qmul_associative (Γ := Δ) L' (power d' j) (power x' j)).eqTrans
    (qmul_congr (.eqRefl L') (power_product d' x' j).eqSymm)
  have readRight : Δ ⊢[PRAAx] inst2 (GaussianRationalFiniteSum.multiplyBody body) j (pairT L' (qmul d' x')) ≐
      qmul L' (power (qmul d' x') j) := by
    simpa only [body, GaussianRationalFiniteGeometric.body_at] using
      GaussianRationalFiniteSum.multiply_body_at body L' j (qmul d' x')
  exact (term_body_at (seriesBuffer L' d' K') K' x' j).eqTrans (row.eqTrans (combined.eqTrans readRight.eqSymm))

private theorem one_add_radius (A D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] qadd qone (radiusPoint A D) ≐ radiusPoint (D+A) D :=
  (qadd_congr (diagonal_point D hD).eqSymm (.eqRefl _)).eqTrans (radius_add_same D A D hD)

private theorem reciprocal_congr {u v : PTm n} (h : Γ ⊢[PRAAx] u ≐ v) :
    Γ ⊢[PRAAx] reciprocal u ≐ reciprocal v := by
  ipra_congr (reciprocal (var 0) : PTm 1) with [h]

private theorem node_fraction (B g S j : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hS : Γ ⊢[PRAAx] le one S) : Γ ⊢[PRAAx]
    qadd qone (qadd (radiusPoint g B) (radiusPoint j S)) ≐
      radiusPoint ((B+g)*S+B*j) (B*S) := by
  have left := (one_add_radius g B hB).eqTrans (radius_rescale (B+g) B S hB hS).eqSymm
  have right := (radius_rescale j S B hS hB).eqSymm.eqTrans
    (radius_congr (mul_comm j B) (mul_comm S B))
  exact (GaussianRationalSumAlgebra.qadd_associative qone (radiusPoint g B) (radiusPoint j S)).eqSymm.eqTrans
    ((qadd_congr left right).eqTrans (radius_add_same _ _ _ (positive_product B S hB hS)))

private theorem residual_fraction (B g S j : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hS : Γ ⊢[PRAAx] le one S) : Γ ⊢[PRAAx]
    qsub qone (qmul (qsub qzero (slope B g)) (radiusPoint j S)) ≐
      radiusPoint ((B+g)*S+B*j) ((B+g)*S) := by
  have hG := le_trans hB (le_add_right B g)
  have neg := (right_product_difference (Γ := Γ) qzero (slope B g) (radiusPoint j S)).eqTrans
    (qsub_congr (qmul_zero_left _) (.eqRefl _))
  have toSum := (qsub_congr (.eqRefl qone) neg).eqTrans
    (GaussianRationalInverseQuadraticAlgebra.subtract_zero_difference qone _)
  exact toSum.eqTrans ((qadd_congr (.eqRefl qone) (radius_multiply B (B+g) j S hG hS)).eqTrans
    (one_add_radius _ _ (positive_product _ _ hG hS)))

/-- Evaluating the generated buffer gives the exact reciprocal correction
times one minus the next geometric power. -/
theorem exact_residual (C B g S j K : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hS : Γ ⊢[PRAAx] le one S) :
    let z := qmul (qsub qzero (slope B g)) (radiusPoint j S)
    Γ ⊢[PRAAx] evaluate (polynomial C B g K) (radiusPoint j S) ≐
      qmul (correction C B g S j) (qsub qone (power z (succ K))) := by
  let v := slope B g
  let h := radiusPoint j S
  let d := qsub qzero v
  let z := qmul d h
  let R := qsub qone z
  let Y := qsub qone (power z (succ K))
  let G := B+g
  let A := G*S+B*j
  let U := qadd qone (qadd (radiusPoint g B) h)
  have hG : Γ ⊢[PRAAx] le one G := le_trans hB (le_add_right B g)
  have hGS := positive_product G S hG hS
  have hBS := positive_product B S hB hS
  have hA : Γ ⊢[PRAAx] le one A := le_trans hGS (le_add_right _ _)
  have re := residual_fraction B g S j hB hS
  have rr : Γ ⊢[PRAAx] reciprocal R ≐ radiusPoint (G*S) A :=
    (reciprocal_congr re).eqTrans (radius_reciprocal A (G*S) hA hGS)
  have ur : Γ ⊢[PRAAx] reciprocal U ≐ radiusPoint (B*S) A :=
    (reciprocal_congr (node_fraction B g S j hB hS)).eqTrans (radius_reciprocal A (B*S) hA hBS)
  have cancel : Γ ⊢[PRAAx] qmul (reciprocal R) R ≐ qone :=
    (qmul_congr rr re).eqTrans (GaussianRationalTravelScaling.inverse_radius A (G*S) hA hGS)
  have scale : Γ ⊢[PRAAx] qmul v (reciprocal R) ≐ reciprocal U :=
    (qmul_congr (.eqRefl v) rr).eqTrans ((radius_multiply B G (G*S) A hG hA).eqTrans
      ((radius_congr (by ipra_ring : Γ ⊢[PRAAx] B*(G*S) ≐ (B*S)*G) (mul_comm G A)).eqTrans
        ((radius_rescale (B*S) A G hA hG).eqTrans ur.eqSymm)))
  let F := GaussianRationalFiniteGeometric.geometricSum z (succ K)
  have series : Γ ⊢[PRAAx] qmul (reciprocal R) Y ≐ F :=
    (qmul_congr (.eqRefl _) (GaussianRationalFiniteGeometric.finite z (succ K)).eqSymm).eqTrans
      ((qmul_associative (reciprocal R) R F).eqSymm.eqTrans ((qmul_congr cancel (.eqRefl F)).eqTrans
        (GaussianPolynomialDeterminantTerms.one_mul_canonical F (GaussianRationalFiniteSum.sum_canonical _ _ _))))
  exact (evaluate_series (qmul C v) d K h).eqTrans
    ((qmul_congr (.eqRefl _) series.eqSymm).eqTrans
      ((qmul_associative (qmul C v) (reciprocal R) Y).eqSymm.eqTrans
        (qmul_congr ((qmul_associative C v (reciprocal R)).eqTrans (qmul_congr (.eqRefl C) scale)) (.eqRefl Y))))

/-- The buffer is uniformly accurate for all nonnegative mesh offsets up
to the given radius. Its denominator is independent of the coefficient data. -/
theorem correction_tail (C B g S j T K : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] le j T)
    (hC : Γ ⊢[PRAAx] bounded C one one) : Γ ⊢[PRAAx]
    distanceBounded (evaluate (polynomial C B g K) (radiusPoint j S))
      (correction C B g S j) (pw T (succ K)) (pw S (succ K)) := by
  let G := B+g
  let A := G*S+B*j
  let v := slope B g
  let d := qsub qzero v
  let h := radiusPoint j S
  let z := qmul d h
  let N := succ K
  let U := qadd qone (qadd (radiusPoint g B) h)
  let M := correction C B g S j
  have hBS := positive_product B S hB hS
  have Ba : Γ ⊢[PRAAx] le (B*S) A :=
    le_trans (Common.mul_le_mul (le_add_right B g) (le_refl S)) (le_add_right _ _)
  have hA := le_trans hBS Ba
  have h1 : Γ ⊢[PRAAx] le one (one : PTm n) := le_refl _
  have hd := (slope_bounds B g hB).andE₂
  have hh := bounded_radius_mono_same hS hj (radius_bounded j S hS)
  have hz : Γ ⊢[PRAAx] bounded z T S := bound_congr (.eqRefl z) (one_mul T) (.eqRefl S)
    (bounded_product_one_left hS hd hh)
  have hp := bounded_power z T S N hS hz
  have hP := pw_one_le hS N
  have hu : Γ ⊢[PRAAx] reciprocal U ≐ radiusPoint (B*S) A :=
    (reciprocal_congr (node_fraction B g S j hB hS)).eqTrans (radius_reciprocal _ _ hA hBS)
  have hU : Γ ⊢[PRAAx] bounded (radiusPoint (B*S) A) one one :=
    bounded_radius_mono _ (B*S) A one one hA h1
      (le_congr (Common.mul_one_right' (B*S)) (one_mul A).eqSymm Ba) (radius_bounded (B*S) A hA)
  have hM : Γ ⊢[PRAAx] bounded M one one := bound_congr (.eqRefl M) (one_mul one) (.eqRefl one)
    (bounded_product_one hC (bound_congr hu.eqSymm (.eqRefl _) (.eqRefl _) hU))
  have zeroDistance := (GaussianReconstructionRoots.distance_zero_iff _ _ _ hP).iffMpr hp
  have residual := difference_distance qone qone (power z N) qzero zero (pw T N) (pw S N) hP
    (GaussianRationalPowerDifference.distance_refl_zero qone _ hP) zeroDistance
  have corrected := GaussianRationalRoundedPower.multiply_distance_bound M _ _ _ _ hP hM
    (GaussianRationalDistanceOrder.distance_congr (.eqRefl _) (GaussianRationalReconstruction.qsub_zero_right _ qone_canonical)
      (zero_add _) (.eqRefl _) residual)
  exact GaussianRationalDistanceOrder.distance_congr (exact_residual C B g S j K hB hS).eqSymm
    (GaussianReciprocalHorner.qmul_one_right _ (GaussianRationalHorner.qmul_canonical _ _))
    (.eqRefl _) (.eqRefl _) corrected

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderMeanCorrectionPolynomial
