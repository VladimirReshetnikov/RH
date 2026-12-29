import IPRADerivations.Analysis.LinearAlgebra.Local.RationalArrowPair
import IPRADerivations.Foundations.BooleanBits
import IPRADerivations.Foundations.BoundedInduction

/-! # Primitive recursive comparison of two finite-precision arrows

Bound the checks for integrality and congruence by the dimensions of
the matrices. The resulting bit tests both directions of the pair,
including the two operator and two projector comparisons. -/

set_option autoImplicit false
set_option maxHeartbeats 1640000
set_option maxRecDepth 31000

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra


open LeanProofs.IPRA.Foundations.BooleanBits (Bit)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm bit bit_subst bit_cases bounded_reflection)
open RationalMatrixAlgebra (integralRect)
open RationalMatrixValuation (modAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_bounded integralRect (p A m r) as integralRectB formula_integralRectB
ipra_bounded modAt (p k A B m r) as modAtB formula_modAtB
ipra_bounded arrowPair (p a e k m A P K L S T) as arrowPairB formula_arrowPairB
  using [formula_integralRectB,formula_modAtB]

private def arrowTest : BFm 11 :=
  arrowPairB (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)
    (var 6) (var 7) (var 8) (var 9) (var 10)

def arrowPairBit (p a e k m A P K L S T : PTm n) :=
  bit arrowTest ![p,a,e,k,m,A,P,K,L,S,T]

ipra_subst arrowPairBit [bit_subst]

theorem arrowPairBit_cases (p a e k m A P K L S T : PTm n) :
    Γ ⊢[PRAAx] Bit (arrowPairBit p a e k m A P K L S T) :=
  bit_cases arrowTest ![p,a,e,k,m,A,P,K,L,S,T]

theorem arrowPairBit_iff (p a e k m A P K L S T : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (arrowPairBit p a e k m A P K L S T ≐ one)
      (arrowPair p a e k m A P K L S T) := by
  have spec := bounded_reflection (Γ := Γ) arrowTest ![p,a,e,k,m,A,P,K,L,S,T]
  rw [arrowTest,formula_arrowPairB,subst_arrowPair] at spec
  exact spec

#print axioms formula_integralRectB
#print axioms formula_modAtB
#print axioms formula_arrowPairB

#print axioms arrowPairBit_cases
#print axioms arrowPairBit_iff

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
