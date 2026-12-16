import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeQuotient
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeResidue
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeBall
import IPRADerivations.Foundations.ConstantRadixPacking
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.BinderTactics

/-! # A fixed-radix word for a column in a quadratic ball

The code only stores scalar residues. Its size is independent of
the conditioning of the metric and of the signs of the coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 11500

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArgmin (rationalLE subst_rationalLE)
open RationalMatrixAlgebra (matEq subst_matEq)
open RationalPositiveDefiniteInverse (quadForm subst_quadForm)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G X Y Z m T q i : PTm n}

open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed packed_lt packed_digit subst_packed)
open GaussianPolynomialDeterminantTerms (cell subst_cell)

def digits : PTm 2 := digit (fstT (var 1)) (cell (sndT (var 1)) (var 0) zero)
def word (X m q : PTm n) := packed digits m (pairT q X) q

ipra_subst word [subst_packed]

theorem digits_at (i X q : PTm n) :
    Γ ⊢[PRAAx] inst2 digits i (pairT q X) ≐ digit q (cell X i zero) := by
  ipra_eval [digits,subst_digit,subst_cell]

theorem digits_lt (X m : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      lt (inst2 digits (var 0) (Syn.shift (pairT q X))) (Syn.shift q)) := by
  ipra_enter [_hi] with [hq] using [subst_pairT]
  exact lt_congr (digits_at _ _ _).eqSymm (.eqRefl _) (digit_lt _ hq)

theorem word_lt (X m : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] lt (word X m q) (pw q m) :=
  packed_lt _ _ _ _ (digits_lt X m hq)

theorem word_digit (X : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] rem (quo (word X m q) (pw q i)) q ≐ digit q (cell X i zero) :=
  (packed_digit _ _ _ _ _ (digits_lt X m hq) hi).eqTrans (digits_at _ _ _)

theorem word_residues (hq : Γ ⊢[PRAAx] le one q) (eq : Γ ⊢[PRAAx] word X m q ≐ word Y m q) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      digit (Syn.shift q) (cell (Syn.shift X) (var 0) zero) ≐
        digit (Syn.shift q) (cell (Syn.shift Y) (var 0) zero)) := by
  ipra_enter [hi] with [hq,eq] using [subst_word,subst_digit,subst_cell]
  exact (word_digit _ hq hi).eqSymm.eqTrans
    ((congrAp2 remF (congrAp2 quoF eq (.eqRefl _)) (.eqRefl _)).eqTrans (word_digit _ hq hi))

theorem word_injective (sg : Γ ⊢[PRAAx] symmetric G m) (pg : Γ ⊢[PRAAx] positivePivots G m)
    (ig : Γ ⊢[PRAAx] integerMatrix G m) (hq : Γ ⊢[PRAAx] le one q)
    (small : Γ ⊢[PRAAx] lt (num 4*T) (q*q))
    (hx : Γ ⊢[PRAAx] ball G X m T) (hy : Γ ⊢[PRAAx] ball G Y m T)
    (eq : Γ ⊢[PRAAx] word X m q ≐ word Y m q) : Γ ⊢[PRAAx] matEq X Y m one := by
  have spec := quotient_spec hq hx.andE₁ hy.andE₁ (word_residues hq eq)
  exact congruent sg pg ig small hx hy spec.andE₁ spec.andE₂

#print axioms word_injective
#print axioms word_lt
#print axioms word_residues

end LeanProofs.IPRA.Analysis.RationalLatticeBox
