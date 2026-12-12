import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselRescale
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRepeatedRows

/-! Apply the original moment budget before restricting the group
index. The level coefficient 2b⁴ costs only 4b⁸ of the b¹² saving. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open GaussianRationalRightMapRank (rightMap)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalMetric (qsub)
open GaussianPositiveRealArithmetic (positive positive_congr)
open SpreadGramError (projection_saving sub_congr)
open SpreadMatrixCompression renaming energy → massSq
open SpreadProjectionPairing (orthogonal)
open SpreadInducedAction (coisometry same_self)
open SpreadRepeatedEnergy (translated repeated restrict_rows copies_of_translated)
open SpreadClassMass (price)
open SpreadLevelScale (coefficient)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem coefficient_fits (b : PTm n) (hb : Γ ⊢[PRAAx] le two b) :
    Γ ⊢[PRAAx] le (coefficient b*coefficient b) (pw b (num 12)) := by
  have f : Γ ⊢[PRAAx] le (num 4) (pw b (num 4)) := by
    have h := pw_le_pw (num 4) hb
    ipra_rw [pw_numeral 2 4] at h
    ipra_le sl h + 12
  have e : Γ ⊢[PRAAx] coefficient b*coefficient b ≐ num 4*pw b (num 8) := by
    unfold coefficient
    ipra_rw [pw_succ b (num 7),pw_succ b (num 6),pw_succ b (num 5),pw_succ b (num 4),
      pw_succ b (num 3),pw_succ b (num 2),pw_succ b (num 1),pw_succ b (num 0),pw_zero b]
    ipra_ring
  have t : Γ ⊢[PRAAx] num 12 ≐ num 4+num 8 := by ipra_ring
  exact le_congr e.eqSymm ((congrAp2 powF t (.eqRefl b)).eqTrans
    (pw_add _ _ _)).eqSymm (mul_le_mul_right _ f)

theorem projected (V : PTm 2) (b d P R F G J y Y : PTm n)
    (hb : Γ ⊢[PRAAx] le two b) (hd : Γ ⊢[PRAAx] le one d) (hj : Γ ⊢[PRAAx] le one J)
    (hp : Γ ⊢[PRAAx] orthogonal P G) (hr : Γ ⊢[PRAAx] coisometry R J G)
    (budget : Γ ⊢[PRAAx] price (J*d) (pw b (num 12)) (massSq F G (d*d))) :
    let Z := rightMap R (rightMap P F G G (d*d)) J G (d*d)
    (Γ ⊢[PRAAx] translated V Z Y J d y) →
      (Γ ⊢[PRAAx] positive (qsub (naturalPoint d) (massSq (dilate Y d (coefficient b)) d d))) := by
  intro Z rows
  have a := price_drop _ _ _ _ budget (projection_saving P F G _ hp)
  have h := price_drop _ _ _ _ a (restrict_rows R Z _ _ _ _ hr (same_self _ _ _))
  have copies := copies_of_translated V Z Y J d y hd rows
  have den := pw_one_le (le_trans (Common.one_le_succ one) hb) (num 12)
  exact positive_congr (sub_congr (.eqRefl _) (dilation_energy _ _ _ hd).eqSymm)
    (rescale d J _ _ _ _ hj den (coefficient_fits b hb) h (repeated _ _ _ _ copies))

#print axioms coefficient_fits
#print axioms projected

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
