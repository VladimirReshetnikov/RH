import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTaylorContribution
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTaylorTarget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaUnivariateCurve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFrobenius
import IPRADerivations.Algebra.FiniteSeries.ProductSumPrefix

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
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Algebra.DividedPowers

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem quadratic_prefix (p k F R S d T h m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hm : Γ ⊢[PRAAx] le m d) :
    let q := pw p k
    let B := quadraticInput p k F R S d h
    let row := fun j => entry (jetMul q F R S (succ d) T
      (jetSum orderExpBody q F (succ d) (succ (quo j two)) B)) m
    Γ ⊢[PRAAx] row d ≐ row m := by
  refine jet_mul_sum_prefix_at _ _ _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq)
    (Common.lt_succ_of_le hm) (Common.succ_le_succ (Division.quo_mono (.eqRefl two) hm)) ?_
  ipra_enter [_hj,lo] with [hp,hq,hF,hR,hm] using [subst_prime,pw,quo,subst_quadraticInput]
  ipra_scope j sh Δ shifting [p,k,F,R,S,d,h]
  have term := quadratic_input_at p' k' F' R' S' d' h' j hp hq hF hR
  refine (entry_congr (jet_mul_congr _ _ _ _ _ (.eqRefl _) term) (.eqRefl _)).eqTrans ?_
  exact jet_mul_monomial_before _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF
    (Common.lt_succ_of_le hm) (le_congr (.eqRefl _) (double_index j)
      (Division.lt_mul_of_quo_lt (.eqRefl two) lo))

theorem weighted_split_at (p k F R S d T A h m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (rows : Γ ⊢[PRAAx] weightedRows p k F R S T A d)
    (hm : Γ ⊢[PRAAx] le m d) :
    let q := pw p k
    let L := actionScalar q F R S
    Γ ⊢[PRAAx] entry (jetMul q F R S (succ d) T
      (quadraticSeries p k F R S d (L (signedResidue p k h)))) m ≐
      L (taylorSum p k m A h) := by
  intro q L
  let B := quadraticInput p k F R S d h
  let z := pairT k (pairT (pairT p m) (pairT A h))
  have pos := le_trans Common.one_le_two hq
  refine (quadratic_prefix p k F R S d T h m hp hq hF hR hm).eqTrans ?_
  refine jet_mul_sum_scalar_at orderExpBody taylorBody q F R S (succ d) T (succ (quo m two))
    B z m (coeffUnit q F R S) pos (Common.lt_succ_of_le hm)
    (scalar_vector_dvd _ _ _ _ pos (rem_zero _)) ?_
  dsimp only [B,z,q] at rows ⊢
  ipra_enter [hj] with [hp,hq,hF,hR,rows,hm] using [subst_prime,pw,quo,subst_coeffUnit,
    subst_weightedRows,subst_quadraticInput]
  ipra_rw [taylor_body] using [subst_coeffScale]
  exact weighted_contribution_at _ _ _ _ _ _ _ _ _ _ _ hp hq hF hR rows hm (Order.le_of_lt_succ hj)

theorem taylor_split_at (p k F R S d a A h m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (rows : let q := pw p k
      Γ ⊢[PRAAx] rawTaylorRows p k F R S (curveHistory q F R S a (coeffZero q F) d) A d)
    (hm : Γ ⊢[PRAAx] le m d) :
    let q := pw p k
    let L := actionScalar q F R S
    Γ ⊢[PRAAx] entry (splitSeries p k F R S d a (L (signedResidue p k h))) m ≐
      L (taylorSum p k m A h) :=
  weighted_split_at _ _ _ _ _ _ _ _ _ _ hp hq hF hR
    (weighted_rows_of_raw _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) rows) hm

theorem taylor_split (p k F R S d a A h : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (rows : let q := pw p k
      Γ ⊢[PRAAx] rawTaylorRows p k F R S (curveHistory q F R S a (coeffZero q F) d) A d) :
    let q := pw p k
    let L := actionScalar q F R S
    Γ ⊢[PRAAx] entry (splitSeries p k F R S d a (L (signedResidue p k h))) d ≐
      L (taylorSum p k d A h) :=
  taylor_split_at p k F R S d a A h d hp hq hF hR rows (le_refl d)

def taylorAt (p k F R S X m A h : PTm n) :=
  let q := pw p k
  scalarVector q F (taylorSum p k m A h) (monicPower q F R S X m)
ipra_subst taylorAt [pw,subst_scalarVector,subst_taylorSum,subst_monicPower]

theorem weighted_taylor_at (p k F R S X d T A h m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (rows : Γ ⊢[PRAAx] weightedRows p k F R S T A d)
    (hm : Γ ⊢[PRAAx] le m d) :
    let q := pw p k
    let V := actionScalar q F R S (signedResidue p k h)
    Γ ⊢[PRAAx] entry (jetRescale q F R S (succ d) X
      (jetMul q F R S (succ d) T (quadraticSeries p k F R S d V))) m ≐ taylorAt p k F R S X m A h := by
  intro q V
  have pos := le_trans Common.one_le_two hq
  have e := weighted_split_at p k F R S d T A h m hp hq hF hR rows hm
  refine (jet_rescale_at q F R S (succ d) X _ m (Common.lt_succ_of_le hm)).eqTrans ?_
  refine (mul_pair_congr q F R S (.eqRefl _) e).eqTrans ?_
  refine (coeff_mul_comm _ _ _ _ _ _ pos hF).eqTrans ?_
  exact (coeff_scalar_left _ _ _ _ _ _ _ pos).eqTrans
    (scalar_right_congr _ _ _ (coeff_power_unit q F R S X m hq hF hR))

theorem curve_taylor_at (p k F R S X d a A h m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (rows : let q := pw p k
      Γ ⊢[PRAAx] rawTaylorRows p k F R S (curveHistory q F R S a (coeffZero q F) d) A d)
    (hm : Γ ⊢[PRAAx] le m d) :
    let q := pw p k
    let V := actionScalar q F R S (signedResidue p k h)
    Γ ⊢[PRAAx] entry (curveSeries p k F R S X d a V) m ≐ taylorAt p k F R S X m A h :=
  weighted_taylor_at _ _ _ _ _ _ _ _ _ _ _ hp hq hF hR
    (weighted_rows_of_raw _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) rows) hm

theorem curve_taylor_vector (p F R S d a A h : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p (d+d)))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p (d+d)) F))
    (rows : let q := pw p (d+d)
      Γ ⊢[PRAAx] rawTaylorRows p (d+d) F R S (curveHistory q F R S a (coeffZero q F) d) A d) :
    let k := d+d
    let q := pw p k
    let X := MonicBasis.basis q F one
    let V := actionScalar q F R S (signedResidue p k h)
    Γ ⊢[PRAAx] entry (curveSeries p k F R S X d a V) d ≐ taylorVector p F d R S A h :=
  curve_taylor_at p (d+d) F R S _ d a A h d hp hq hF hR rows (le_refl d)

#print axioms quadratic_prefix
#print axioms weighted_split_at
#print axioms weighted_taylor_at
#print axioms taylor_split_at
#print axioms taylor_split
#print axioms curve_taylor_at
#print axioms curve_taylor_vector

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
