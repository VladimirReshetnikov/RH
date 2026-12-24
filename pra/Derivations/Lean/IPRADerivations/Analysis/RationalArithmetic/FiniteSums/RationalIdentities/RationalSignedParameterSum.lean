import IPRADerivations.Foundations.SignedParameterSum
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSignedSquares

/-! # Encoding a signed sum with four parameters as a rational sum -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSignedParameterSum

open_ipra
open LeanProofs.IPRA.Foundations
open RationalIntegerNormalization (integerCode integerCode_congr)
open RationalSignedSquares (encode encode_at sum_integer)
open private pack read from IPRADerivations.Foundations.SignedParameterSum

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (a b c d : PTm n) := pairT (pairT a b) (pairT c d)
ipra_subst data

def body (f : ZT 5) := encode ⟨pack f.pos,pack f.neg⟩

theorem body_at (f : ZT 5) (a b c d i : PTm n) :
    Γ ⊢[PRAAx] inst2 (body f) i (data a b c d) ≐ integerCode (f.subst ![i,a,b,c,d]) := by
  rw [body,encode_at]
  exact integerCode_congr (ZT.eq_of_parts (read f.pos a b c d i) (read f.neg a b c d i))

theorem sum_body (f : ZT 5) (a b c d j : PTm n) :
    Γ ⊢[PRAAx] RationalFiniteSum.sum (body f) j (data a b c d) ≐
      integerCode (SignedParameterSum.sum f a b c d j) :=
  sum_integer ⟨pack f.pos,pack f.neg⟩ j (data a b c d)

#print axioms body_at
#print axioms sum_body

end LeanProofs.IPRA.Analysis.RationalSignedParameterSum
