import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicValuation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKroneckerProduct

/-! # Repeating a cyclic operator

Tensoring with an identity repeats the operator without changing
its period. The valuation of the determinant of I − U is multiplied
by the number of copies.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalArgmin (rationalEq)
open RationalBlockTriangular (zeroMat)
open RationalDivision (rationalEq_trans rationalEq_symm)
open RationalKroneckerProduct (matKron matKron_id matKron_congr_matEq matKron_sub_left
  matMul_matKron determinant_matKron_id_right integralRect_matKron subst_matKron)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub_congr_matEq)
open RationalPrimeValuation (nonzero value congr_value value_power)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m U N : PTm n}

def copies (U m P : PTm n) := matKron U (identityMat P) m m P P
ipra_subst copies [subst_matKron,subst_identityMat]

theorem power_copies (U m P i : PTm n) :
    Γ ⊢[PRAAx] matEq (power (copies U m P) (m*P) i) (copies (power U m i) m P) (m*P) (m*P) := by
  ipra_binduct i using [subst_power,subst_matEq,subst_copies]
  · ipra_rw [power_zero,power_zero] using [subst_matEq,subst_copies]
    exact matEq_symm (matKron_id _ _)
  · ipra_step [ih] using [subst_power,subst_matEq,subst_copies]
    ipra_rw [power_succ,power_succ] using [subst_matEq,subst_copies]
    refine matEq_trans (matMul_congr_right _ _ _ _ ih) ?_
    exact matEq_trans (matMul_matKron _ _ _ _ _ _ _ _ _ _)
      (matKron_congr_matEq (matEq_refl _ _ _) (matMul_id_left _ _ _))

theorem difference_copies (U m P : PTm n) :
    Γ ⊢[PRAAx] matEq (difference (copies U m P) (m*P)) (copies (difference U m) m P)
      (m*P) (m*P) :=
  matEq_symm (matEq_trans (matKron_sub_left _ _ _ _ _ _ _)
    (matSub_congr_matEq (matKron_id m P) (matEq_refl _ _ _)))

theorem determinant_difference_copies (U m P : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant (difference (copies U m P) (m*P)) (m*P))
      (RationalScalarPowerGaussianEmbedding.power (determinant (difference U m) m) P) :=
  rationalEq_trans (determinant_congr_matEq _ _ _ (difference_copies U m P))
    (determinant_matKron_id_right _ _ _)

theorem value_difference_copies (P : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (free : Γ ⊢[PRAAx] nonzero (determinant (difference U m) m)) :
    let z := determinant (difference (copies U m P) (m*P)) (m*P)
    Γ ⊢[PRAAx] nonzero z ⋏ ZT.eq (value p z)
      (ZT.ofNat P*value p (determinant (difference U m) m)) := by
  have base := value_power _ _ P hp free
  have t := congr_value _ _ _ hp base.andE₁ (determinant_difference_copies U m P)
  exact .andI t.andE₁ (by ipra_lc ZT.toZ_eq t.andE₂ + ZT.toZ_eq base.andE₂)

theorem period_copies (P : PTm n)
    (period : Γ ⊢[PRAAx] matEq (power U m N) (identityMat m) m m) :
    Γ ⊢[PRAAx] matEq (power (copies U m P) (m*P) N) (identityMat (m*P)) (m*P) (m*P) :=
  matEq_trans (power_copies U m P N)
    (matEq_trans (matKron_congr_matEq period (matEq_refl _ _ _)) (matKron_id m P))

theorem integral_copies (P : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] integralRect p U m m) :
    Γ ⊢[PRAAx] integralRect p (copies U m P) (m*P) (m*P) :=
  integralRect_matKron _ _ _ _ _ _ _ hp h (integralRect_identityMat _ _ hp)

#print axioms power_copies
#print axioms value_difference_copies
#print axioms period_copies
#print axioms integral_copies

end LeanProofs.IPRA.Analysis.RationalCyclicAction
