import IPRADerivations.Algebra.DividedPowers.SignedTaylorRows
import IPRADerivations.Algebra.FiniteSeries.EvenMonomialRead
import IPRADerivations.Algebra.FiniteSeries.MonomialScale
import IPRADerivations.Algebra.FiniteSeries.ScalarUnits
import IPRADerivations.Algebra.FiniteSeries.QuadraticTaylorResidue
import IPRADerivations.Algebra.FiniteSeries.QuadraticSeriesEvaluation
import IPRADerivations.Algebra.FiniteSeries.ScalarProductSum

/-! # One contribution to the product with a signed quadratic exponential -/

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
open ExponentialScalar (weight)
open FiniteExponential (powerCode signedResidue subst_signedResidue signed_power_agreement)
open RationalPrimeDivisibility
open RationalDeterminantPrimeIntegral (integral_normalize)
open RationalQuadraticExponential

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem signed_weight_power (p k F R S h j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) :
    let q := pw p k
    let L := scalarImage q F R S
    Γ ⊢[PRAAx] coeffScale q F (weight p k (j+j) j)
      (coeffPower q F R S (L (signedResidue p k h)) j) ≐
        L (signedWeight p k j (powerCode h j)) := by
  intro q L
  have pos := le_trans Common.one_le_two hq
  have t := scalar_residue p k _ hp (integral_normalize p one (FiniteExponential.power h j) hp
    (le_refl one) (ValuationMul.not_dvd_one hp.andE₁))
  have v := scalar_residue p k _ hp (integral_normalize p one
    (LogarithmExponentialCoefficients.value h) hp (le_refl one) (ValuationMul.not_dvd_one hp.andE₁))
  have eq := residues hp (q_agree_embed hp
    (agree_chain hp (reverse_agreement hp (signed_power_agreement p k h _ j hp v)) t))
  refine (scalar_right_congr _ _ _ (coeff_power_scaled_unit q F R S _ j hq hF hR)).eqTrans ?_
  exact (scalar_right_congr _ _ _ (coeff_scale_residue q F _ _ _ pos eq)).eqTrans
    (scale_mul _ _ _ _ _ pos)

def quadraticInput (p k F R S d h : PTm n) :=
  let q := pw p k
  let V := scalarImage q F R S (signedResidue p k h)
  jetMainData p k F R S (coeffUnit q F R S) zero (succ d) (jetMonomial q F (succ d) two V)
omit [Coefficients] [ModularCoefficients] in
ipra_subst quadraticInput [pw,subst_scalarImage,subst_signedResidue,subst_jetMainData,
  subst_coeffUnit,subst_jetMonomial]

theorem quadratic_input_at (p k F R S d h j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) :
    let q := pw p k
    Γ ⊢[PRAAx] inst2 orderExpBody j (quadraticInput p k F R S d h) ≐
      jetMonomial q F (succ d) (j+j)
        (scalarImage q F R S (signedWeight p k j (FiniteExponential.powerCode h j))) := by
  intro q
  let V := scalarImage q F R S (signedResidue p k h)
  refine (order_exp_at _ _ _ _ _ _ _ _ _).eqTrans ?_
  refine (jet_scaled_monomial_power q F R S (succ d) (weight p k (j+j) j) two V j
    ((p+one)*j) hq hF hR).eqTrans ?_
  exact jet_monomial_congr _ _ _ (double_index j) (signed_weight_power _ _ _ _ _ _ _ hp hq hF hR)

theorem weighted_contribution_at (p k F R S T A d h m j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (rows : Γ ⊢[PRAAx] weightedRows p k F R S T A d)
    (hm : Γ ⊢[PRAAx] le m d) (hj : Γ ⊢[PRAAx] le j (quo m two)) :
    let q := pw p k
    let Z := inst2 orderExpBody j (quadraticInput p k F R S d h)
    Γ ⊢[PRAAx] entry (jetMul q F R S (succ d) T Z) m ≐
      scalarImage q F R S (taylorWeight p k m A h j) := by
  intro q Z
  have pos := le_trans Common.one_le_two hq
  have he := le_congr (double_index j) (.eqRefl _) (Division.mul_le_of_le_quo (.eqRefl two) hj)
  have term := quadratic_input_at p k F R S d h j hp hq hF hR
  refine (entry_congr (jet_mul_congr q F R S (succ d) (.eqRefl T) term) (.eqRefl _)).eqTrans ?_
  refine (jet_mul_monomial_at _ _ _ _ _ _ _ _ _ pos hF
    (Common.lt_succ_of_le hm) he).eqTrans ?_
  refine (coeff_mul_comm _ _ _ _ _ _ pos hF).eqTrans ?_
  let i := monus m (j+j)
  have row : Γ ⊢[PRAAx] entry T i ≐ Cleared.scalarImage (pw p k) F R S (signedWeight p k i (entry A i)) := by
    unfold weightedRows at rows
    refine Prf.impE ?_ (le_trans (Common.monus_le_self m (j+j)) hm)
    ipra_elims rows at [i] using [subst_entry,Cleared.subst_scalarImage,subst_signedWeight,pw]
  exact (mul_pair_congr q F R S row (.eqRefl _)).eqTrans
    (scalar_unit_product _ _ _ _ _ _ hq hF hR)

theorem taylor_contribution_at (p k F R S H A d h m j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (rows : Γ ⊢[PRAAx] rawTaylorRows p k F R S H A d)
    (hm : Γ ⊢[PRAAx] le m d) (hj : Γ ⊢[PRAAx] le j (quo m two)) :
    let q := pw p k
    let T := sequence readT (succ d) (derivativeRows p k F d H)
    let Z := inst2 orderExpBody j (quadraticInput p k F R S d h)
    Γ ⊢[PRAAx] entry (jetMul q F R S (succ d) T Z) m ≐
      scalarImage q F R S (taylorWeight p k m A h j) :=
  weighted_contribution_at _ _ _ _ _ _ _ _ _ _ _ hp hq hF hR
    (weighted_rows_of_raw _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) rows) hm hj

theorem taylor_contribution (p k F R S H A d h j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (rows : Γ ⊢[PRAAx] rawTaylorRows p k F R S H A d)
    (hj : Γ ⊢[PRAAx] le j (quo d two)) :
    let q := pw p k
    let T := sequence readT (succ d) (derivativeRows p k F d H)
    let Z := inst2 orderExpBody j (quadraticInput p k F R S d h)
    Γ ⊢[PRAAx] entry (jetMul q F R S (succ d) T Z) d ≐
      scalarImage q F R S (taylorWeight p k d A h j) :=
  taylor_contribution_at p k F R S H A d h d j hp hq hF hR rows (le_refl d) hj

#print axioms signed_weight_power
#print axioms quadratic_input_at
#print axioms weighted_contribution_at
#print axioms taylor_contribution_at
#print axioms taylor_contribution

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
