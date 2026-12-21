import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselPrimeRational

/-! For approximate character identities charge only the error
in the scalar means. The bound on the real part follows by adding
the square of the difference from one. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (subst_survivors)
open SpreadDualVolume (subst_dimension)
open LeanProofs.IPRA.Analysis
open SpreadClassPairing (character)
open SpreadGramError (subst_inner)
open SpreadMatrixTrace (subst_tr)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalHorner (subst_qadd subst_qmul)
open GaussianRationalConjugation (subst_point)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianPositiveRealArithmetic (positive_add positive_congr subst_positive)
open SpreadSplit.Dilation (subst_key)
open GaussianRationalMetric (distanceBounded subst_bounded subst_distanceBounded)
open GaussianRationalConjugation (point_bound)
open GaussianRationalRoundedPower (distance_mul_left_one)
open SpreadGramError (mixed_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem excess_of_unit (x y : PTm n) (h : Γ ⊢[PRAAx] distanceBounded x y one one) :
    Γ ⊢[PRAAx] excess x y := by
  have a := cost_of_radius (qsub x y) one one (le_refl _) h
  have b := square_positive (Γ := Γ) (qsub (qsub x y) (naturalPoint one))
  refine positive_congr ?_ (positive_add _ _ a b)
  unfold square naturalPoint
  ipra_gauss_eq

def closeMeans (Y V : PTm 2) (G B D y z : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift G) ⟶ distanceBounded (inst2 Y (var 0) (Syn.shift y))
    (inst2 V (var 0) (Syn.shift z)) (Syn.shift B) (Syn.shift D))

ipra_subst closeMeans [Syn.subst_shift,Syn.shift_subst]

theorem pairing_error (X Y V : PTm 2) (G K B D x y z : PTm n)
    (hd : Γ ⊢[PRAAx] le one D)
    (bound : Γ ⊢[PRAAx] capped X G K x)
    (e : Γ ⊢[PRAAx] closeMeans Y V G B D y z) :
    Γ ⊢[PRAAx] distanceBounded (SpreadGramError.inner X Y G x y)
      (SpreadGramError.inner X V G x z) (G*(K*B)) D := by
  unfold SpreadGramError.inner
  ipra_qsum_dist (K*B) D [hg] with [hd]
  have a := point_bound _ _ _ (le_refl _) (bound.allOpen.wk.impE hg)
  have b := e.allOpen.wk.impE hg
  ipra_rw [mixed_at X Y,mixed_at X V] using [subst_distanceBounded,subst_qmul]
  simpa only [Syn.shift,PTm.subst_mul] using distance_mul_left_one hd a b

#print axioms excess_of_unit
#print axioms pairing_error

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
