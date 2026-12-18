import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftFamily
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricRestriction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange

/-! # Realizing any rational multiplier by a scalar lift

Use the identity on a line, with scalar M. Its correction factor is
the canonical rational code for M, including when M has a denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalLiftCompression

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq)
open RationalArithmetic (recode multiply subst_multiply)
open RationalCyclicAction (commute_id)
open RationalDivision (multiply_one_left multiply_rationalEq_congr rationalEq_of_eq
  rationalEq_recode rationalEq_trans)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open RationalLiftChainExchange (metricGram_id_basis)
open RationalMatrixAlgebra
open RationalPrimeValuationOrder (value_one nonzero_of_rationalEq)
open RationalProductValues (regular)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalScalarPowerGaussianEmbedding (power_succ power_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem compressed_identity (m : PTm n) :
    Γ ⊢[PRAAx] matEq (compressed (identityMat m) (identityMat m) (identityMat m) m m)
      (identityMat m) m m := by
  have h := nonzero_of_rationalEq (Γ := Γ) (value_one two prime_two).andE₁
    (rationalEq_trans (determinant_congr_matEq _ _ m (metricGram_id_basis (identityMat m) m))
      (determinant_identityMat _))
  have e := compressed_restricted (U := identityMat m) h (matEq_symm (commute_id _ _))
  exact matEq_trans (matEq_symm (matMul_id_left _ _ _))
    (matEq_trans (matEq_symm e.andE₁) (matMul_id_right _ _ _))

namespace Lift

def scalar (M : PTm n) : Lift n :=
  ⟨identityMat one,identityMat one,identityMat one,one,one,M⟩

theorem scalar_factor (M : PTm n) : Γ ⊢[PRAAx] (scalar M).factor ≐ recode M := by
  have e := rationalEq_trans (Γ := Γ)
    (determinant_congr_matEq _ _ one (compressed_identity one)) (determinant_identityMat one)
  have q := (power_succ (Γ := Γ) M zero).eqTrans
    ((multiply_congr (power_zero _) (.eqRefl _)).eqTrans (multiply_one_left _))
  exact (multiply_rationalEq_congr e
    (rationalEq_trans (rationalEq_of_eq q) (rationalEq_recode _))).eqTrans (multiply_one_left _)

theorem scalar_entry (M : PTm 2) (i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (scalar M).factor i x ≐ inst2 (multiply scalarOne M) i x := by
  rw [factor_at]
  simp only [atEntry,scalar,inst2,subst_identityMat,one,PTm.subst_succ,PTm.subst_zero,
    subst_multiply,subst_scalarOne]
  exact (scalar_factor _).eqTrans (multiply_one_left _).eqSymm

theorem scalar_at (M : PTm 2) (i x : PTm n) :
    Γ ⊢[PRAAx] rationalEq (inst2 (scalar M).factor i x) (inst2 M i x) := by
  have h := scalar_entry (Γ := Γ) M i x
  rw [show inst2 (multiply scalarOne M) i x = multiply scalarOne (inst2 M i x) by
    simp only [inst2,subst_multiply,subst_scalarOne]] at h
  exact rationalEq_trans (rationalEq_of_eq (h.eqTrans (multiply_one_left _))) (rationalEq_recode _)

theorem scalar_regular {M : PTm 2} {m x : PTm n} (h : Γ ⊢[PRAAx] regular M m x) :
    Γ ⊢[PRAAx] regular (scalar M).factor m x := by
  unfold regular
  ipra_enter [hi]
  exact nonzero_of_rationalEq (h.allOpen.wk.impE hi) (scalar_at M _ _)

#print axioms compressed_identity
#print axioms scalar_factor
#print axioms scalar_entry
#print axioms scalar_at
#print axioms scalar_regular

end Lift
end LeanProofs.IPRA.Analysis.RationalLiftCompression
