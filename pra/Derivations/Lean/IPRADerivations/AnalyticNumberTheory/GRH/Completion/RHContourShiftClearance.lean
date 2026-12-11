import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourShiftedSeed
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerWithError

/-! A larger clearance at the original base pays for the rightward shift. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourShiftClearance

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open AgreementChainModel (centreApart)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalLowerWithError (lower_after_error)
open GaussianRationalMetric (qnegative qsub)
open GaussianRationalReciprocal (bound_congr bounded_negative)
open RHContourShiftedSeed (rightCentre)
open RHContourThreeSides (base)
open TubeMarksNodes (factor_at factorsApart subst_factorsApart)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem moved_lower (J F r : PTm n) (hF : Γ ⊢[PRAAx] le one F)
    (room : Γ ⊢[PRAAx] lower (qsub (base J) r) two F) :
    Γ ⊢[PRAAx] lower (qsub (rightCentre J F) r) one F := by
  let w := radiusPoint one (num 8*F)
  have h₈ : Γ ⊢[PRAAx] le one (num 8*F) := by ipra_pos with [hF]
  have e : Γ ⊢[PRAAx] qsub (qsub (base J) r) (qsub (rightCentre J F) r) ≐ qnegative w := by
    ipra_gauss_eq using [rightCentre, w]
  have near := bounded_radius_mono _ _ _ one F h₈ hF
    (by ipra_le! with [hF]) (bounded_negative w one (num 8*F) h₈ (radius_bounded _ _ h₈))
  exact lower_after_error _ _ one one F (le_refl one) hF
    (lower_congr (.eqRefl _) (by ipra_ring) (.eqRefl _) room) (bound_congr e.eqSymm (.eqRefl _) (.eqRefl _) near)

theorem moved_factors (J F R : PTm n) (hF : Γ ⊢[PRAAx] le one F)
    (room : Γ ⊢[PRAAx] factorsApart R (base J) two F) :
    Γ ⊢[PRAAx] factorsApart R (rightCentre J F) one F := by
  unfold factorsApart
  ipra_enter [hi] with [hF,room] using [subst_factorsApart,rightCentre,base]
  ipra_scope i sh Δ shifting [J,F,R]
  exact moved_lower J' F' (entry R' i) hF (factor_at _ _ _ _ _ room hi)

theorem right_clearance (J F rb Ru Rt : PTm n) (hF : Γ ⊢[PRAAx] le one F)
    (room : Γ ⊢[PRAAx] centreApart rb Ru Rt (base J) two F) :
    Γ ⊢[PRAAx] centreApart rb Ru Rt (rightCentre J F) one F :=
  .andI (moved_factors J F Ru hF room.andE₁)
    (.andI (moved_factors J F Rt hF room.andE₂.andE₁)
      (moved_lower J F rb hF room.andE₂.andE₂))

#print axioms right_clearance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourShiftClearance
