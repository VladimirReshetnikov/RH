import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxResidueUnitary
import IPRADerivations.Foundations.BoundedInduction
import IPRADerivations.Foundations.BoundedRetention

/-! # A primitive recursive test for a pair of translation words

Compile the two inverse tests at the full modulus and the fixed
reader index zero. A nonzero result retains the pair for enumeration. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm bit_subst bit_nonzero_iff)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_bounded readerTests (T P U V a L H K b c d p) as readerTestsB formula_readerTestsB

private def translationTest : BFm 10 :=
  readerTestsB (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)
    (var 7) (var 8) (var 9) (var 7) zero

def translationBit (T P U V a L H K b c : PTm n) : PTm n :=
  Foundations.BoundedSyntax.bit translationTest ![T,P,U,V,a,L,H,K,b,c]

ipra_subst translationBit [bit_subst]

theorem translation_bit (T P U V a L H K b c : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (neg (translationBit T P U V a L H K b c ≐ zero))
      (readerTests T P U V a L H K b c K zero) := by
  have h := bit_nonzero_iff (Γ := Γ) translationTest ![T,P,U,V,a,L,H,K,b,c]
  rw [translationTest,formula_readerTestsB,subst_readerTests,PTm.subst_zero] at h
  exact h

#print axioms formula_readerTestsB
#print axioms subst_translationBit
#print axioms translation_bit

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
