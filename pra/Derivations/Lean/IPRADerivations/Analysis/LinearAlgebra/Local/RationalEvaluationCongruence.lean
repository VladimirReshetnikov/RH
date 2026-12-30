import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRowCongruence
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalEvaluationGram

/-! # Testing evaluation columns one table at a time

After restricting the source to X, the individual tables may
factor through different left matrices. Only the final right
matrix C is shared. The rank bound for the sum thus depends on
the row count of C and does not grow with the number of summands. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalRowProducts

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalMatrixAlgebra
open RationalMatrixValuation (modAt congrAt lowerAt from_difference of_integral integral_of_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p l s d x L k X u b C : PTm n} {h w a F T : PTm 2}

theorem evaluation_congruence (hp : Γ ⊢[PRAAx] prime p)
    (f : Γ ⊢[PRAAx] modularFactors p l h w a F T s d x (matMul L X d k u) u b C) :
    Γ ⊢[PRAAx] modAt p l (matMul (evaluations h w F s d k x L) X s k u)
      (matMul (combine h w T s b x) C s b u) s u :=
  congrAt hp (combine_mod_factor hp f) (matMul_assoc _ _ _ _ _ _ _) (matEq_refl _ _ _)

theorem integral_of_congruence {Z B : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (wf : Γ ⊢[PRAAx] wellFormedRect Z s u)
    (model : Γ ⊢[PRAAx] integralRect p B s u)
    (cong : Γ ⊢[PRAAx] modAt p l Z B s u) :
    Γ ⊢[PRAAx] integralRect p Z s u :=
  integral_of_bound hp wf (from_difference hp (lowerAt (zero_le _) cong) (of_integral hp model))

theorem evaluation_test (hp : Γ ⊢[PRAAx] prime p)
    (model : Γ ⊢[PRAAx] integralRect p (matMul (combine h w T s b x) C s b u) s u)
    (f : Γ ⊢[PRAAx] modularFactors p l h w a F T s d x (matMul L X d k u) u b C) :
    let Z := evaluations h w F s d k x L
    Γ ⊢[PRAAx] integralRect p (matMul Z X s k u) s u ⋏
      modAt p l (matMul Z X s k u) (matMul (combine h w T s b x) C s b u) s u := by
  intro Z
  have eq := evaluation_congruence hp f
  exact .andI (integral_of_congruence hp (wellFormedRect_matMul _ _ _ _ _) model eq) eq

#print axioms evaluation_congruence
#print axioms integral_of_congruence
#print axioms evaluation_test

end LeanProofs.IPRA.Analysis.RationalRowProducts
