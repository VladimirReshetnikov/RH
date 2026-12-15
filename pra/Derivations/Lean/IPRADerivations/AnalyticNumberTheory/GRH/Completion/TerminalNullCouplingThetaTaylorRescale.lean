import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTaylorSeries
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaQuadraticRescale

/-! # Corrected rational coefficients after a common change of variable

At each index multiply the raw derivative by z^i before applying its
factorial weight. Only one additional equality is needed for the
quadratic numerator, at exponent two. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Algebra.DividedPowers
open LeanProofs.IPRA.Analysis.RationalQuadraticExponential (series)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scaledRawRow (p k F R S z H A i : PTm n) :=
  let q := pw p k
  coeffMul q F R S (coeffPower q F R S z i) (inst2 readT i H) ≐
    actionScalar q F R S (signedResidue p k (entry A i))
ipra_subst scaledRawRow [pw,subst_coeffMul,subst_coeffPower,subst_inst2,subst_actionScalar,
  subst_signedResidue,subst_entry]

theorem weighted_after_rescale (p k F R S z H A d : PTm n)
    (hq : Γ ⊢[PRAAx] le one (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (rows : Γ ⊢[PRAAx] Fm.all (le (var 0) (Syn.shift d) ⟶
      scaledRawRow (Syn.shift p) (Syn.shift k) (Syn.shift F) (Syn.shift R) (Syn.shift S)
        (Syn.shift z) (Syn.shift H) (Syn.shift A) (var 0))) :
    let T := sequence readT (succ d) (derivativeRows p k F d H)
    Γ ⊢[PRAAx] weightedRows p k F R S (jetRescale (pw p k) F R S (succ d) z T) A d := by
  unfold weightedRows
  ipra_enter [hi] with [hq,hF] using [subst_jetRescale,subst_sequence,subst_derivativeRows,pw]
  have live := Common.lt_succ_of_le hi
  refine (jet_rescale_at _ _ _ _ _ _ _ _ live).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (.eqRefl _)
    ((sequence_decode readT live).eqTrans (readT_row (derivative_row_at _ _ _ _ _ _ hi)))).eqTrans ?_
  refine (coeff_scalar_right _ _ _ _ _ _ _ hq hF).eqTrans ?_
  exact (scalar_right_congr _ _ _ (rows.allOpen.wk.impE hi)).eqTrans (scale_mul _ _ _ _ _ hq)

theorem curve_rational_rescale (p k F R S X d a V z A h : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (rows : let q := pw p k
      let T := sequence readT (succ d) (clearedCurve p k F R S a (coeffZero q F) d)
      Γ ⊢[PRAAx] weightedRows p k F R S (jetRescale q F R S (succ d) z T) A d)
    (weight : let q := pw p k
      Γ ⊢[PRAAx] coeffMul q F R S (coeffPower q F R S z two) V ≐
        actionScalar q F R S (signedResidue p k h)) :
    let q := pw p k
    Γ ⊢[PRAAx] jetRescale q F R S (succ d) z (curveSeries p k F R S X d a V) ≐
      scaledRationalSeries p k F R S X d (series p d A h) := by
  let q := pw p k
  let T := sequence readT (succ d) (clearedCurve p k F R S a (coeffZero q F) d)
  refine (jet_rescale_comm q F R S (succ d) z X _ hq hF hR).eqTrans ?_
  refine .eqTrans ?_ (weighted_rational_series _ _ _ _ _ _ _ _ _ _ hp hq hF hR rows)
  refine jet_rescale_congr _ _ _ _ _ (.eqRefl _) ?_
  refine (jet_rescale_mul q F R S (succ d) z T _ hq hF hR).eqTrans ?_
  refine jet_mul_congr _ _ _ _ _ (.eqRefl _) ?_
  refine (quadratic_rescale p k F R S d z V hq hF hR).eqTrans ?_
  ipra_rw [weight] using [subst_quadraticSeries]

#print axioms weighted_after_rescale
#print axioms curve_rational_rescale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
