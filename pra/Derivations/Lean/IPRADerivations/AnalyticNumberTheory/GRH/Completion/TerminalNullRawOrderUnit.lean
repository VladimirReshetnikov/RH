import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRawOrderValue

/-! An empty direction list contributes the rational unit, independently of the denominator scale. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.RawOrder

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalFillingKronecker (totalDegree)
open TerminalJetExponential (divisor)
open Products (fact)
open RationalIntegerNormalization (subst_normalize)
open RationalGaussianEmbedding (scalarOne)
open RationalDeterminantPrimeIntegral (integral subst_integral)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence subst_entry sequence_decode)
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

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.RawOrder
