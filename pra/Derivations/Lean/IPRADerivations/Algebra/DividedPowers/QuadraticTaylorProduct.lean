import IPRADerivations.Algebra.DividedPowers.QuadraticTaylorTerm
import IPRADerivations.Algebra.DividedPowers.TranslatedSeries
import IPRADerivations.Algebra.FiniteSeries.ProductSumPrefix

/-! # Taylor coefficients of a translated curve with a signed quadratic exponential -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)
open LeanProofs.IPRA.Analysis
open FiniteExponential (powerCode signedResidue subst_signedResidue signed_power_agreement)
open RationalPrimeDivisibility
open RationalDeterminantPrimeIntegral (integral_normalize)
open RationalQuadraticExponential

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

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
    let L := scalarImage q F R S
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
    (ModularCoefficients.coeff_scale_dvd _ _ _ _ pos (rem_zero _)) ?_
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
    let L := scalarImage q F R S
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
    let L := scalarImage q F R S
    Γ ⊢[PRAAx] entry (splitSeries p k F R S d a (L (signedResidue p k h))) d ≐
      L (taylorSum p k d A h) :=
  taylor_split_at p k F R S d a A h d hp hq hF hR rows (le_refl d)

theorem weighted_taylor_at (p k F R S X d T A h m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (rows : Γ ⊢[PRAAx] weightedRows p k F R S T A d)
    (hm : Γ ⊢[PRAAx] le m d) :
    let q := pw p k
    let V := scalarImage q F R S (signedResidue p k h)
    Γ ⊢[PRAAx] entry (jetRescale q F R S (succ d) X
      (jetMul q F R S (succ d) T (quadraticSeries p k F R S d V))) m ≐ quadraticTaylorAt p k F R S X m A h := by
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
    let V := scalarImage q F R S (signedResidue p k h)
    Γ ⊢[PRAAx] entry (curveSeries p k F R S X d a V) m ≐ quadraticTaylorAt p k F R S X m A h :=
  weighted_taylor_at _ _ _ _ _ _ _ _ _ _ _ hp hq hF hR
    (weighted_rows_of_raw _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) rows) hm

#print axioms quadratic_prefix
#print axioms weighted_split_at
#print axioms taylor_split_at
#print axioms taylor_split
#print axioms weighted_taylor_at
#print axioms curve_taylor_at

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
