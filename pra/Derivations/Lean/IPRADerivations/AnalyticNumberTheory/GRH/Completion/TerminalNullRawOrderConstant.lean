import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRawOrderUnit

/-! A well-formed rational is the power sum of a single record with no directions. -/

set_option autoImplicit false
set_option maxHeartbeats 810000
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
  have term := power_body_at (Γ := Γ) p W D (singleton z) zero
  have read : Γ ⊢[PRAAx] inst2 powerBody zero (powerData p W D (singleton z)) ≐ z := by
    refine term.eqTrans ?_
    ipra_rw [singleton_at z zero (le_refl one)] using [subst_powerTerm]
    exact (pack_term _ _ _ _ _ _ _ _ _).eqTrans
      ((multiply_congr (.eqRefl _) (empty_fraction _ _ _)).eqTrans (multiply_one_right _ hz))
  exact (RationalAlgebra.add_congr (RationalGaussianRealPart.rational_sum_zero _ _) read).eqTrans
    ((RationalAlgebra.add_commutative _ _).eqTrans (TerminalJetExponential.add_zero_right _ hz))

#print axioms singleton_at
#print axioms singleton_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.RawOrder
