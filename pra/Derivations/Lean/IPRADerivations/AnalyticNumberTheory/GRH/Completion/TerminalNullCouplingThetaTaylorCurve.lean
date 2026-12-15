import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTaylorContribution
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTaylorTarget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaUnivariateCurve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFrobenius

/-! # Extracting a rational Taylor vector from the stored curve

Only the unweighted derivatives of the theta coordinate are compared
with the signed table. All higher powers of the quadratic parameter,
both factorial weights and the final rescaling are computed here. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem taylor_split (p k F R S d a A h : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (rows : let q := pw p k
      Γ ⊢[PRAAx] rawTaylorRows p k F R S (curveHistory q F R S a (coeffZero q F) d) A d) :
    let q := pw p k
    let L := actionScalar q F R S
    Γ ⊢[PRAAx] entry (splitSeries p k F R S d a (L (signedResidue p k h))) d ≐
      L (taylorSum p k d A h) := by
  intro q L
  let H := curveHistory q F R S a (coeffZero q F) d
  let T := sequence readT (succ d) (derivativeRows p k F d H)
  let B := quadraticInput p k F R S d h
  let z := pairT k (pairT (pairT p d) (pairT A h))
  have pos := le_trans Common.one_le_two hq
  refine jet_mul_sum_scalar_at orderExpBody taylorBody q F R S (succ d) T (succ (quo d two))
    B z d (coeffUnit q F R S) pos (Common.lt_succ_of_le (le_refl d))
    (scalar_vector_dvd _ _ _ _ pos (rem_zero _)) ?_
  dsimp only [T,H,B,z,q] at rows ⊢
  ipra_enter [hj] with [hp,hq,hF,hR,rows] using [subst_prime,pw,quo,subst_sequence,
    subst_derivativeRows,subst_curveHistory,subst_coeffZero,subst_coeffUnit,subst_rawTaylorRows,
    subst_quadraticInput]
  ipra_rw [taylor_body] using [subst_coeffScale]
  exact taylor_contribution _ _ _ _ _ _ _ _ _ _ hp hq hF hR rows (Order.le_of_lt_succ hj)

theorem curve_taylor_vector (p F R S d a A h : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p (d+d)))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p (d+d)) F))
    (rows : let q := pw p (d+d)
      Γ ⊢[PRAAx] rawTaylorRows p (d+d) F R S (curveHistory q F R S a (coeffZero q F) d) A d) :
    let k := d+d
    let q := pw p k
    let X := MonicBasis.basis q F one
    let V := actionScalar q F R S (signedResidue p k h)
    Γ ⊢[PRAAx] entry (curveSeries p k F R S X d a V) d ≐ taylorVector p F d R S A h := by
  intro k q X V
  have pos := le_trans Common.one_le_two hq
  have e := taylor_split p k F R S d a A h hp hq hF hR rows
  refine (jet_rescale_at q F R S (succ d) X _ d (Common.lt_succ_of_le (le_refl d))).eqTrans ?_
  refine (mul_pair_congr q F R S (.eqRefl _) e).eqTrans ?_
  refine (coeff_mul_comm _ _ _ _ _ _ pos hF).eqTrans ?_
  exact (coeff_scalar_left _ _ _ _ _ _ _ pos).eqTrans
    (scalar_right_congr _ _ _ (coeff_power_unit q F R S X d hq hF hR))

#print axioms taylor_split
#print axioms curve_taylor_vector

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
