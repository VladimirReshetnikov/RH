import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTensorValuation
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRegularIntegral

/-! # Entrywise valuation bounds from the value of a regular operator at the unit -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockRank (blockMetric_one)
open RationalIntegralBlocks (integerBasis integral_of_integer wellFormedRect_regRep)
open RationalMatrixAlgebra
open RationalSplitColumn (inject evaluator_integer evaluator_vector)
open RationalStarAlgebraTraceForm (regRep inRegAlg algCoords)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p E a h x P : PTm n} {s : ZT n}

theorem inject_bound (m : PTm n) (hp : Γ ⊢[PRAAx] prime p) (v : Γ ⊢[PRAAx] bound p x h one s) :
    Γ ⊢[PRAAx] bound p (inject m h x) (m*h) m s := by
  have t := tensor_integral_left hp (integralRect_identityMat p m hp) v
  ipra_rw [Common.mul_one_right m] at t using [subst_bound]
  exact t

theorem regRep_bound (hp : Γ ⊢[PRAAx] prime p) (basis : Γ ⊢[PRAAx] integerBasis E h)
    (v : Γ ⊢[PRAAx] bound p x h one s) : Γ ⊢[PRAAx] bound p (regRep E h x) h h s := by
  have eq := evaluator_vector (Γ := Γ) E one h x
  have b := integral_left hp (integral_of_integer hp (evaluator_integer one basis))
    (inject_bound (one*h) hp v)
  ipra_rw [one_mul h] at eq using [subst_matEq]
  ipra_rw [one_mul h] at b using [subst_bound]
  exact of_equal hp (matEq_symm (matEq_trans eq (blockMetric_one _ h))) b

theorem integral_regRep (hp : Γ ⊢[PRAAx] prime p) (basis : Γ ⊢[PRAAx] integerBasis E h)
    (v : Γ ⊢[PRAAx] bound p x h one (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] integralRect p (regRep E h x) h h :=
  integral_of_bound hp (wellFormedRect_regRep _ _ _) (regRep_bound hp basis v)

theorem regular_bound (hp : Γ ⊢[PRAAx] prime p) (basis : Γ ⊢[PRAAx] integerBasis E h)
    (reg : Γ ⊢[PRAAx] inRegAlg E a h P) (v : Γ ⊢[PRAAx] bound p (algCoords P a h) h one s) :
    Γ ⊢[PRAAx] bound p P h h s :=
  of_equal hp reg (regRep_bound hp basis v)

#print axioms regRep_bound
#print axioms integral_regRep
#print axioms regular_bound

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
