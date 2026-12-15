import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.PowerSums

/-! # A constant as a one-record rational power sum -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7900

namespace LeanProofs.IPRA.Analysis.GradedExponential

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open GRH.TerminalFillingKronecker (totalDegree)
open Products (fact)
open RationalIntegerNormalization (subst_normalize)
open RationalGaussianEmbedding (scalarOne)
open RationalSumConstants (multiply_one_right)
open RationalAlgebra (multiply_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem unit_power (a b : PTm n) (h : Γ ⊢[PRAAx] b ≐ zero) :
    Γ ⊢[PRAAx] pw a b ≐ one := by
  ipra_rw [h,pw_zero]

private theorem normalized_one (a b : PTm n) (h : Γ ⊢[PRAAx] a ≐ one) (k : Γ ⊢[PRAAx] b ≐ one) :
    Γ ⊢[PRAAx] RationalIntegerNormalization.normalize (ZT.ofNat a) b ≐ scalarOne := by
  ipra_rw [h,k] using [subst_normalize,ZT.subst_ofNat]

theorem empty_whole (p W D J A : PTm n) :
    Γ ⊢[PRAAx] powerWhole p W D J A zero zero ≐ zero := by
  unfold powerWhole exponentialGrade totalDegree
  refine (congrAp2 quoF ?_ (.eqRefl _)).eqTrans (quo_zero _)
  exact (add_zero _).eqTrans ((congrAdd (mul_zero _) (sum_zero _ _)).eqTrans (zero_add _))

theorem empty_fraction (p W D : PTm n) :
    Γ ⊢[PRAAx] powerFraction p W D zero zero zero zero zero ≐ scalarOne := by
  refine normalized_one _ _ ?_ ?_
  · exact (congrMul (unit_power _ _ (empty_whole _ _ _ _ _))
      (prod_zero _ _)).eqTrans (one_mul _)
  · exact (congrMul (pw_zero p) (fact_zero zero)).eqTrans (one_mul _)

#print axioms empty_whole
#print axioms empty_fraction

def singleton (z : PTm n) := sequence (var 1) one (packPower zero zero zero zero zero z)
ipra_subst singleton

theorem singleton_at (z i : PTm n) (hi : Γ ⊢[PRAAx] lt i one) :
    Γ ⊢[PRAAx] entry (singleton z) i ≐ packPower zero zero zero zero zero z := by
  refine (sequence_decode (var 1) hi).eqTrans ?_
  ipra_eval []

theorem singleton_sum (p W D z : PTm n) (hz : Γ ⊢[PRAAx] RationalNormalForm.wellFormed z) :
    Γ ⊢[PRAAx] powerSum p W D (singleton z) one ≐ z := by
  unfold powerSum
  refine (RationalFiniteSum.sum_succ _ zero _).eqTrans ?_
  have read : Γ ⊢[PRAAx] inst2 powerBody zero (powerData p W D (singleton z)) ≐ z := by
    refine (power_body_at _ _ _ _ _).eqTrans ?_
    ipra_rw [singleton_at z zero (le_refl one)] using [subst_powerTerm]
    exact (pack_term _ _ _ _ _ _ _ _ _).eqTrans
      ((multiply_congr (.eqRefl _) (empty_fraction _ _ _)).eqTrans (multiply_one_right _ hz))
  exact (RationalAlgebra.add_congr (RationalGaussianRealPart.rational_sum_zero _ _) read).eqTrans
    ((RationalDivision.add_zero_left _).eqTrans (RationalNormalForm.normalize_fixed_point _ hz))

#print axioms singleton_at
#print axioms singleton_sum

end LeanProofs.IPRA.Analysis.GradedExponential
