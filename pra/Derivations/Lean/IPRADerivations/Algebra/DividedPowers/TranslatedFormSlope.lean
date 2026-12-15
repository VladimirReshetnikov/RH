import IPRADerivations.Algebra.DividedPowers.TranslatedSplitSlope
import IPRADerivations.Algebra.DividedPowers.TranslatedSlopeRows
import IPRADerivations.Algebra.FiniteSeries.FrobeniusGram

/-! # Evaluate one list of derivative coefficients at every linear form -/

set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 8400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem curve_slope_taylor (p k F R S X d L a h B : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hom : Γ ⊢[PRAAx] wordHomogeneous (pw p k) F d L one B) :
    let q := pw p k
    let N := wordLength d L
    Γ ⊢[PRAAx] curveSlope p k F R S X d L a h B ≐
      taylorAt slopeBody q F R S N (succ d) (jetAct q F R S N X B) (slopeData p k F R S d a h) := by
  have deg := word_homogeneous_act _ _ R S _ _ _ X _ hom
  have low := word_linear_vanish _ _ _ _ _ deg
  refine (jet_add_congr _ _ _ (.eqRefl _)
    (jet_act_scaled_coeff _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq)).eqSymm).eqTrans ?_
  exact taylor_linear_quadratic _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR low (le_refl _)

theorem slope_agreement_of_rows [ModularCoefficients] (f : PTm 2) (p k F R S X d L a h m x B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (form : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) B)
    (hom : Γ ⊢[PRAAx] wordHomogeneous (pw p k) F d L one B)
    (rows : Γ ⊢[PRAAx] slopeRows f p k F R S X d a h m x) :
    let A := taylorAt f (pw p k) F R S (wordLength d L) (succ d) B x
    Γ ⊢[PRAAx] slopeAgreement p k F R S X d L a h B A m := by
  have eq := slope_weights_of_rows f p k F R S X d L a h m x B hq hF hR form hom rows
  have src := curve_slope_taylor p k F R S X d L a h B hq hF hR hom
  exact (cleared_derivative_weights p k F R S X d L _ hp hF).eqTrans
    (eq.eqTrans (degree_weights_congr degreeClassWeight _ _ _ _ _ src.eqSymm))

#print axioms curve_slope_taylor
#print axioms slope_agreement_of_rows

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
