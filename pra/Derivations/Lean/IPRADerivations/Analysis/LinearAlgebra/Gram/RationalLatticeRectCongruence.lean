import IPRADerivations.Core.EvalTactics
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeQuotient
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeDigitCongruence
import IPRADerivations.Foundations.ConstantRadixPacking

/-! # Packing all the entries of a rectangular matrix modulo a level -/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed subst_packed packed_same)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalIntegralBlocks (integerRect subst_integerRect integer_at)
open RationalLocalInversion (scaleMat scaleMat_at subst_scaleMat)
open RationalMatrixAlgebra (matEq matEq_at subst_matEq)
open RationalMatrixTraceAndProjectors (matSub matSub_at subst_matSub)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y Z M q t i j : PTm n}

def entryDigit : PTm 2 :=
  digit (fstT (var 1)) (cell (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0))

def rowKey (X M i t : PTm n) := packed entryDigit t (pairT M (pairT X i)) M

ipra_subst rowKey [subst_packed]

theorem entryDigit_at (M X i j : PTm n) :
    Γ ⊢[PRAAx] inst2 entryDigit j (pairT M (pairT X i)) ≐ digit M (cell X i j) := by
  ipra_eval [entryDigit,subst_digit,subst_cell]

theorem entry_same (hm : Γ ⊢[PRAAx] le one M)
    (ix : Γ ⊢[PRAAx] integerRect X q t) (iy : Γ ⊢[PRAAx] integerRect Y q t)
    (iz : Γ ⊢[PRAAx] integerRect Z q t)
    (e : Γ ⊢[PRAAx] matEq (matSub X Y q t) (scaleMat (natCode M) Z q t) q t)
    (hi : Γ ⊢[PRAAx] lt i q) (hj : Γ ⊢[PRAAx] lt j t) :
    Γ ⊢[PRAAx] digit M (cell X i j) ≐ digit M (cell Y i j) :=
  digit_congruent hm (integer_at ix hi hj) (integer_at iy hi hj) (integer_at iz hi hj)
    (RationalArgmin.rationalEq_congr (matSub_at _ _ _ _ _ _ hi hj)
      (scaleMat_at _ _ _ _ _ _ hi hj) (matEq_at e hi hj))

theorem rowKey_same (hm : Γ ⊢[PRAAx] le one M)
    (ix : Γ ⊢[PRAAx] integerRect X q t) (iy : Γ ⊢[PRAAx] integerRect Y q t)
    (iz : Γ ⊢[PRAAx] integerRect Z q t)
    (e : Γ ⊢[PRAAx] matEq (matSub X Y q t) (scaleMat (natCode M) Z q t) q t)
    (hi : Γ ⊢[PRAAx] lt i q) :
    Γ ⊢[PRAAx] rowKey X M i t ≐ rowKey Y M i t := by
  apply packed_same
  ipra_enter [hj] with [hm,ix,iy,iz,e,hi] using [subst_pairT,subst_integerRect,subst_matEq,
    subst_matSub,subst_scaleMat,subst_natCode]
  exact (entryDigit_at _ _ _ _).eqTrans ((entry_same hm ix iy iz e hi hj).eqTrans
    (entryDigit_at _ _ _ _).eqSymm)

#print axioms rowKey_same

end LeanProofs.IPRA.Analysis.RationalLatticeBox
