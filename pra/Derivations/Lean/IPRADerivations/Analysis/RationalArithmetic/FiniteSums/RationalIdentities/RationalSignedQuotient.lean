import IPRADerivations.Core.EvalTactics
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSignedSquares

/-! # Signed integer vectors divided by a common positive denominator

The rational entries are canonical even when the numerator program
uses redundant integer pairs. Their squared norm is the signed norm
divided by the square of the denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.Analysis.RationalSignedQuotient

open_ipra
open LeanProofs.IPRA.Foundations.SignedGram (square square_at)
open RationalIntegerNormalization (normalize subst_normalize normalize_integer normalize_preserves_value)
open RationalSignedCommonDenominator (sum_normalize represented_normalize)
open RationalSignedInteger (normalize_one)
open RationalArithmetic (multiply subst_multiply subst_represents)
open RationalSignedPairing (squares)
open GaussianRationalSyntheticBounds (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D x i j N a : PTm n} {f : ZB}

def quotient (f : ZB) : PTm 2 := normalize (f.val (var 0) (sndT (var 1))) (fstT (var 1))

theorem at_index (f : ZB) (i D x : PTm n) :
    Γ ⊢[PRAAx] inst2 (quotient f) i (pairT D x) ≐ normalize (f.val i x) D := by
  ipra_eval [quotient,subst_normalize,ZB.subst_val]

theorem at_equal (hd : Γ ⊢[PRAAx] le one D) (e : Γ ⊢[PRAAx] ZT.eq (f.val i x) (f.val j x)) :
    Γ ⊢[PRAAx] inst2 (quotient f) i (pairT D x) ≐ inst2 (quotient f) j (pairT D x) :=
  (at_index _ _ _ _).eqTrans (Prf.eqTrans (represented_normalize _ _ _ hd
    (RationalNormalForm.normalize_well_formed _ D hd)
    (GaussianRationalHorner.scalar_congr (.eqRefl _) e (.eqRefl _) (normalize_preserves_value _ _ hd)))
    (at_index _ _ _ _).eqSymm)

theorem at_nat (hd : Γ ⊢[PRAAx] le one D)
    (e : Γ ⊢[PRAAx] ZT.eq (f.val i x) (ZT.ofNat D * ZT.ofNat a)) :
    Γ ⊢[PRAAx] inst2 (quotient f) i (pairT D x) ≐ natCode a :=
  (at_index _ _ _ _).eqTrans ((normalize_integer _ _ _ hd e).eqTrans (normalize_one _).eqSymm)

theorem quotient_squares (f : ZB) (N x : PTm n) (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] squares (quotient f) N (pairT D x) ≐ normalize ((square f).sum N x) (D*D) := by
  refine sum_normalize _ _ _ _ _ _ (Common.one_le_mul _ _ hd hd) ?_
  ipra_enter [_hi] with [hd] using [subst_represents,ZB.subst_val]
  rw [square_at]
  unfold inst2
  rw [subst_multiply]
  apply RationalRepresentations.represents_multiply <;>
    exact GaussianRationalHorner.scalar_congr (at_index _ _ _ _).eqSymm (ZT.derive rfl) (.eqRefl _)
      (normalize_preserves_value _ _ hd)

theorem squares_nat (hd : Γ ⊢[PRAAx] le one D)
    (e : Γ ⊢[PRAAx] ZT.eq ((square f).sum N x) (ZT.ofNat (D*D) * ZT.ofNat a)) :
    Γ ⊢[PRAAx] squares (quotient f) N (pairT D x) ≐ natCode a :=
  (quotient_squares _ _ _ hd).eqTrans
    ((normalize_integer _ _ _ (Common.one_le_mul _ _ hd hd) e).eqTrans (normalize_one _).eqSymm)

#print axioms at_equal
#print axioms squares_nat

end LeanProofs.IPRA.Analysis.RationalSignedQuotient
