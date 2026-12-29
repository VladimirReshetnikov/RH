import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicCommutation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHornerColumns
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPaddedCharacteristic
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalScalarHornerIntegral
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.NaturalAgreement

/-! # Matrix powers as integral Horner evaluations

The coefficient program reads from the leading term. A single initial
one followed by zeros gives the monomial at every truncation degree. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalBlockTriangular (subst_matAdd matAdd_congr_matEq matAdd_zero_left)
open RationalCyclicAction (power subst_power power_zero power_succ commute_power)
open RationalGaussianEmbedding (scalarOne scalarZero)
open RationalMatrixAlgebra
open RationalMatrixScaling (subst_scalarMat)
open RationalPrimeDivisibility (nat_integral)
open RationalSignedInteger (natCode subst_natCode natCode_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p j d : PTm n}

def monomial : PTm 2 := natCode (eqb zero (var 0))

@[simp] theorem inst2_monomial (i y : PTm n) :
    inst2 monomial i y = natCode (eqb zero i) := by
  simp only [monomial,inst2,subst_natCode,subst_eqb,PTm.subst_zero,Syn.subst_var,
    Matrix.cons_val_zero]

theorem monomial_zero (y : PTm n) : Γ ⊢[PRAAx] inst2 monomial zero y ≐ scalarOne := by
  rw [inst2_monomial]
  exact natCode_congr (eqb_of_eq (.eqRefl zero))

theorem monomial_succ (i y : PTm n) : Γ ⊢[PRAAx] inst2 monomial (succ i) y ≐ scalarZero := by
  rw [inst2_monomial]
  exact natCode_congr (eqb_of_ne (Common.ne_of_lt (Order.lt_succ_of_le (zero_le i))))

theorem monomial_integral (d : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] coefficientsIntegral monomial p d zero := by
  unfold coefficientsIntegral
  ipra_enter [_hi] with [hp] using [subst_prime,RationalDeterminantPrimeIntegral.subst_integral,
    subst_inst2]
  exact nat_integral _ _ hp

theorem scalarHorner_monomial_prefix (A m : PTm n) (hj : Γ ⊢[PRAAx] le j d) :
    Γ ⊢[PRAAx] matEq (scalarHorner monomial A m d zero (succ j)) (power A m j) m m := by
  ipra_binduct_upto j using [subst_matEq,subst_scalarHorner,subst_power]
  · ipra_rw [power_zero] using [subst_matEq]
    exact scalarHorner_monic A m d (monomial_zero zero)
  ipra_step [ih,hi] with [hj] using [subst_matEq,subst_scalarHorner,subst_power]
  ipra_scope i _ _ shifting [A,m]
  ipra_rw [scalarHorner_succ monomial A' m' zero (le_trans hi hj),monomial_succ i zero,
    power_succ] using [subst_matEq,subst_matAdd,subst_scalarMat]
  exact ipra_chain matEq_trans [matAdd_congr_matEq (scalarMat_zero m')
    (matMul_congr_left A' m' m' m' ih),matAdd_zero_left _ _ _,
    matEq_symm (commute_power _ (matEq_refl _ _ _))]

theorem scalarHorner_monomial (A m j : PTm n) :
    Γ ⊢[PRAAx] matEq (scalarHorner monomial A m j zero (succ j)) (power A m j) m m :=
  scalarHorner_monomial_prefix A m (le_refl j)

#print axioms monomial_zero
#print axioms monomial_succ
#print axioms monomial_integral
#print axioms scalarHorner_monomial_prefix
#print axioms scalarHorner_monomial

end LeanProofs.IPRA.Analysis.RationalMatrixHorner
