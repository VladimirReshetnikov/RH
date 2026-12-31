import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRegularTransition
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTranslatedInverseColumns

/-! # A common rational isometry and an integral local transition

The left factor depends only on the two global frames. The right
factor is computed from the local matrices at the chosen prime.
Neither of the two integral changes of frame has to be a unit. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 39000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalIntegralBlocks (integerBasis)
open RationalMatrixAlgebra
open RationalMatrixValuation (integral_of_unit_columns)
open RationalProjectedEnergy (equalGramData block_gram_nonzero)
open RationalStarAlgebraTraceForm (isCommRatAlg stdCol)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def localFrame (E a H p g Y U h : PTm n) :=
  isometry E a H U h g ⋏ integralRect p (frame g Y (U*h)) (U*h) (U*h)

ipra_subst localFrame [subst_isometry,subst_integralRect,subst_frame]

def localFactor (E a H p U h g g' Y Z : PTm n) :=
  let m := U*h
  let γ := quotient Y Z m
  let k := quotient (frame g' Z m) (frame g Y m) m
  isometry E a H U h γ ⋏ isometry E a H U h k ⋏
    integralRect p k m m ⋏ matEq g (matMul (matMul γ g' m m m) k m m m) m m

ipra_subst localFactor [subst_isometry,subst_integralRect,subst_matEq,subst_matMul,subst_quotient,
  subst_frame]

theorem local_factor_of_gram (Y V : PTm 2) (E a H p U h x i j g g' : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hh : Γ ⊢[PRAAx] le one h)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E a h) (basis : Γ ⊢[PRAAx] integerBasis E h)
    (unit : Γ ⊢[PRAAx] matEq a (stdCol h zero) h one)
    (sym : Γ ⊢[PRAAx] symmetric H h) (pd : Γ ⊢[PRAAx] positivePivots H h)
    (l : Γ ⊢[PRAAx] regularGL E a U h (inst2 Y i x))
    (r : Γ ⊢[PRAAx] regularGL E a U h (inst2 Y j x))
    (fl : Γ ⊢[PRAAx] localFrame E a H p g (inst2 Y i x) U h)
    (fr : Γ ⊢[PRAAx] localFrame E a H p g' (inst2 Y j x) U h)
    (nl : Γ ⊢[PRAAx] nearInverse p (frame g (inst2 Y i x) (U*h)) V U h (pairT i x))
    (nr : Γ ⊢[PRAAx] nearInverse p (frame g' (inst2 Y j x) (U*h)) V U h (pairT j x))
    (eq : Γ ⊢[PRAAx] equalGramData Y V H U h x i j) :
    Γ ⊢[PRAAx] localFactor E a H p U h g g' (inst2 Y i x) (inst2 Y j x) := by
  have gl := quotient_isometry alg sym pd l r eq.andE₁
  have loc := transition_isometry alg sym pd fl.andE₁ fr.andE₁ l r eq.andE₁
  have nz := block_gram_nonzero H _ U h sym pd l.andE₂
  have b := regular_frame alg fr.andE₁.andE₁ r
  have cols := transition_columns Y V H p _ _ U h x i j hp hh nz eq nl nr b.andE₂ fr.andE₂
  have int := integral_of_unit_columns hp basis hh unit loc.andE₁.andE₁
    (wellFormedRect_matMul _ _ _ _ _) cols
  exact .andI gl (.andI loc (.andI int
    (factor g g' _ _ _ fl.andE₁.andE₁.andE₂ fr.andE₁.andE₁.andE₂ l.andE₂ r.andE₂)))

#print axioms subst_localFrame
#print axioms subst_localFactor
#print axioms local_factor_of_gram

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
