import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalSignedInteger
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalDotBound
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSignedCommonDenominator
import IPRADerivations.Foundations.SignedGram

/-! # Exact rational coding of signed integer vectors and their norms -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.Analysis.RationalSignedSquares

open_ipra
open LeanProofs.IPRA.Foundations.SignedGram (square square_at)
open RationalIntegerNormalization (integerCode subst_integerCode integerCode_congr)
open RationalSignedInteger (normalize_one represents_one code_mul)
open RationalFiniteSum (sum)
open RationalSignedPairing (squares)
open RationalArithmetic (multiply subst_multiply subst_represents)
open RationalSignedCommonDenominator (sum_normalize)
open GaussianRationalSyntheticBounds (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a : PTm n}

def encode (f : ZB) : PTm 2 := integerCode ⟨f.pos,f.neg⟩

theorem encode_at (f : ZB) (i x : PTm n) :
    inst2 (encode f) i x = integerCode (f.val i x) := by
  simp only [encode,inst2,subst_integerCode,ZT.subst,ZB.val]

theorem encode_nat {z : ZT n} (h : Γ ⊢[PRAAx] ZT.eq z (ZT.ofNat a)) :
    Γ ⊢[PRAAx] integerCode z ≐ natCode a :=
  (integerCode_congr h).eqTrans (normalize_one _).eqSymm

theorem sum_integer (f : ZB) (N x : PTm n) :
    Γ ⊢[PRAAx] sum (encode f) N x ≐ integerCode (f.sum N x) := by
  refine (sum_normalize _ _ _ _ _ _ (le_refl one) ?_).eqTrans (normalize_one _)
  ipra_enter [_hi] using [subst_represents,ZB.subst_val]
  rw [encode_at]
  exact represents_one _

theorem square_at_code (f : ZB) (i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (multiply (encode f) (encode f)) i x ≐ integerCode ((square f).val i x) := by
  rw [square_at]
  change Γ ⊢[PRAAx] Syn.subst ![i,x] (multiply (encode f) (encode f)) ≐ _
  rw [subst_multiply]
  change Γ ⊢[PRAAx] multiply (inst2 (encode f) i x) (inst2 (encode f) i x) ≐ _
  rw [encode_at]
  exact code_mul _ _

theorem squares_integer (f : ZB) (N x : PTm n) :
    Γ ⊢[PRAAx] squares (encode f) N x ≐ integerCode ((square f).sum N x) := by
  unfold squares
  refine (sum_normalize _ _ _ _ _ _ (le_refl one) ?_).eqTrans (normalize_one _)
  ipra_enter [_hi] using [subst_represents,ZB.subst_val]
  ipra_rw [square_at_code] using [subst_represents,subst_integerCode,ZB.subst_val]
  exact represents_one _

theorem squares_nat (f : ZB) (N x : PTm n)
    (h : Γ ⊢[PRAAx] ZT.eq ((square f).sum N x) (ZT.ofNat a)) :
    Γ ⊢[PRAAx] squares (encode f) N x ≐ natCode a :=
  (squares_integer _ _ _).eqTrans (encode_nat h)

#print axioms sum_integer
#print axioms squares_nat

end LeanProofs.IPRA.Analysis.RationalSignedSquares
