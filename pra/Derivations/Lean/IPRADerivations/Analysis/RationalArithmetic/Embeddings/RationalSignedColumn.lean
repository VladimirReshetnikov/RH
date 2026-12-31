import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalIntegerNormalization
import IPRADerivations.Foundations.SignedSums

/-! # Rational codes for the entries of a signed column -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSignedSquares

open_ipra
open RationalIntegerNormalization (integerCode subst_integerCode)

variable {n : ℕ}

def encode (f : ZB) : PTm 2 := integerCode ⟨f.pos,f.neg⟩

theorem encode_at (f : ZB) (i x : PTm n) :
    inst2 (encode f) i x = integerCode (f.val i x) := by
  simp only [encode,inst2,subst_integerCode,ZT.subst,ZB.val]

#print axioms encode_at

end LeanProofs.IPRA.Analysis.RationalSignedSquares
