import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiMatrixArguments
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiProductCongruence
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.TeichmullerMatrixSum

/-! # The two Jacobi matrices and their product on a lifted eigenvector

The companion sum omits the first two residues. Each matrix is
integral and independent of precision. On a lifted eigenvector the
product acts by q, as follows from the scalar character sum identity. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi

open_ipra
open Primes (prime)
open TeichmullerWeights (matrixSum subst_matrixSum sum_integer sum_acts root)
open LeanProofs.IPRA.Analysis
open RationalIntegralBlocks (integerRect integral_of_integer)
open RationalMatrixAlgebra (matEq_refl matMul integralRect)
open RationalMatrixValuation (acts acts_congr acts_rem acts_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q k j h M v T U m r : PTm n}

def jacobiMatrix (q j v T m : PTm n) := matrixSum arguments q (pairT q j) q v T m
def companionMatrix (q j v T m : PTm n) :=
  matrixSum companions (monus q two) (pairT q j) q v T m
ipra_subst jacobiMatrix [subst_matrixSum,subst_pairT]
ipra_subst companionMatrix [subst_matrixSum,subst_pairT]

theorem matrix_integers (q j v : PTm n) (ht : Γ ⊢[PRAAx] integerRect T m m) :
    Γ ⊢[PRAAx] integerRect (jacobiMatrix q j v T m) m m ⋏
      integerRect (companionMatrix q j v T m) m m :=
  .andI (sum_integer _ _ _ _ _ ht) (sum_integer _ _ _ _ _ ht)

theorem jacobi_acts (j : PTm n) (hq : Γ ⊢[PRAAx] prime q)
    (hk : Γ ⊢[PRAAx] le one k) (hh : Γ ⊢[PRAAx] le one h) (hv : Γ ⊢[PRAAx] le one v)
    (ht : Γ ⊢[PRAAx] integralRect q T m m) (hu : Γ ⊢[PRAAx] integralRect q U m r)
    (hit : Γ ⊢[PRAAx] acts q k T U m r (root q k (primitiveSeed q) h)) :
    Γ ⊢[PRAAx] acts q k (jacobiMatrix q j v T m) U m r (value q k j (h*v)) :=
  acts_congr hq (matEq_refl _ _ _) (arguments_power q j _)
    (sum_acts arguments q (pairT q j) hq hk hh hv ht hu hit)

theorem product_acts (hq : Γ ⊢[PRAAx] prime q) (hk : Γ ⊢[PRAAx] le one k)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h*M)
    (hm : Γ ⊢[PRAAx] le two M) (unit : Γ ⊢[PRAAx] gcd v M ≐ one)
    (hj : Γ ⊢[PRAAx] neg (dvd M j)) (next : Γ ⊢[PRAAx] neg (dvd M (succ j)))
    (ht : Γ ⊢[PRAAx] integerRect T m m) (hu : Γ ⊢[PRAAx] integralRect q U m r)
    (hit : Γ ⊢[PRAAx] acts q k T U m r (root q k (primitiveSeed q) h)) :
    Γ ⊢[PRAAx] acts q k
      (matMul (jacobiMatrix q j v T m) (companionMatrix q j v T m) m m m) U m r q := by
  have hv := Common.one_le_of_pos (Euler.pos_of_cop hm unit)
  have t := integral_of_integer hq ht
  have a := integral_of_integer hq (matrix_integers q j v ht).andE₁
  refine acts_rem hq hu (product_at_level hq hk hh level hm unit hj next)
    (acts_mul hq a (jacobi_acts j hq hk hh hv t hu hit) ?_)
  exact acts_congr hq (matEq_refl _ _ _) (companions_power q j _)
    (sum_acts companions (monus q two) (pairT q j) hq hk hh hv t hu hit)

#print axioms subst_jacobiMatrix
#print axioms subst_companionMatrix
#print axioms matrix_integers
#print axioms jacobi_acts
#print axioms product_acts

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi
