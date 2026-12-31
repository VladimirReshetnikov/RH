import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPrimeSupport
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNormDivisibility

/-! # Solving an equation with a complementary factor

For AB = BA = kI the canonical solution to AW = Y is W = (B/k)Y.
It is integral at every prime where Y is integral and, at divisors of k,
an integral solution exists. The chosen solution is a matrix expression
in B and Y, which will preserve regular block structure. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.Analysis.RationalNormRows

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalDivision (reciprocal)
open RationalLocalQuotient (quotient subst_quotient quotient_of_multiple)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat_mul_left scaleMat_mul_right)
open RationalMatrixValuation (leftDivides)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {l k A B m r Y : PTm n}

def factorSolution (k B Y m r : PTm n) := matMul (quotient k B m) Y m m r

ipra_subst factorSolution [subst_matMul,subst_quotient]

theorem factor_solution (Y r : PTm n) (pos : Γ ⊢[PRAAx] le one k)
    (ab : Γ ⊢[PRAAx] factor A B m k) :
    Γ ⊢[PRAAx] matEq Y (matMul A (factorSolution k B Y m r) m m r) m r := by
  have inv := matEq_trans (scaleMat_mul_left (reciprocal (natCode k)) A B m m m)
    (quotient_of_multiple k _ _ m pos (matEq_symm ab))
  exact matEq_symm (matEq_trans (matEq_symm (matMul_assoc A (quotient k B m) Y m m m r))
    (matEq_trans (matMul_congr_left Y m m r inv) (matMul_id_left Y m r)))

theorem factor_solution_of_divides (hl : Γ ⊢[PRAAx] prime l)
    (pos : Γ ⊢[PRAAx] le one k) (ba : Γ ⊢[PRAAx] factor B A m k)
    (sol : Γ ⊢[PRAAx] leftDivides l A Y m r) :
    Γ ⊢[PRAAx] integralRect l (factorSolution k B Y m r) m r := by
  have inv : Γ ⊢[PRAAx] matEq (matMul (quotient k B m) A m m m) (identityMat m) m m :=
    matEq_trans (scaleMat_mul_right (reciprocal (natCode k)) B A m m m)
      (quotient_of_multiple k _ _ m pos (matEq_symm ba))
  unfold leftDivides at sol
  ipra_obtain ⟨iw,eq⟩ := sol with [hl,inv] using [subst_prime,subst_integralRect,subst_matEq,
    subst_matMul,subst_quotient,subst_identityMat,subst_factorSolution]
  unfold factorSolution
  refine integralRect_congr_matEq _ _ _ _ _ hl (wellFormedRect_matMul _ _ _ _ _) ?_ iw
  exact matEq_trans (matMul_congr_right _ _ _ _ eq)
    (matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
      (matEq_trans (matMul_congr_left _ _ _ _ inv) (matMul_id_left _ _ _)))

theorem factor_solution_integral (hl : Γ ⊢[PRAAx] prime l)
    (pos : Γ ⊢[PRAAx] le one k) (ab : Γ ⊢[PRAAx] pair A B m k)
    (iy : Γ ⊢[PRAAx] integralRect l Y m r)
    (inc : Γ ⊢[PRAAx] dvd l k ⟶ leftDivides l A Y m r) :
    Γ ⊢[PRAAx] integralRect l (factorSolution k B Y m r) m r := by
  ipra_cases eq_or_ne (rem k l) zero as [dv,nd] with [hl,pos,ab,iy,inc]
  · exact factor_solution_of_divides hl pos ab.andE₂.andE₂.andE₂ (inc.impE dv)
  exact integralRect_matMul _ _ _ _ _ _ hl (inverse_at_unit hl nd ab).andE₁ iy

#print axioms factor_solution
#print axioms factor_solution_of_divides
#print axioms factor_solution_integral

end LeanProofs.IPRA.Analysis.RationalNormRows
