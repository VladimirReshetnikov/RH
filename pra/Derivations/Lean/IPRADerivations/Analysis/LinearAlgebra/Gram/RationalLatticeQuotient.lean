import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeResidue
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralBlocks
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceAndProjectors

/-! # Exact quotient for integral rectangles in one residue class -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArgmin (subst_rationalEq)
open RationalDeterminantPrimeIntegral (integerRow)
open RationalDivision (rationalEq_of_eq)
open RationalIntegralBlocks (integerRect subst_integerRect integer_at)
open RationalLocalInversion (scaleMat scaleMat_at subst_scaleMat)
open RationalMatrixAlgebra (matEq matEqRow denominatorOf_congr)
open RationalMatrixTraceAndProjectors (matSub matSub_at subst_matSub)
open RationalSupMetric (subst_denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y q m i : PTm n}

private def body : PTm 3 :=
  let z := sndT (var 2)
  step (fstT (var 2)) (cell (fstT z) (var 0) (var 1)) (cell (sndT z) (var 0) (var 1))

def rectQuotient (q X Y m t : PTm n) := table body m t (pairT q (pairT X Y))

ipra_subst rectQuotient [subst_table]

theorem rectQuotient_at (q X Y m t i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j t) :
    Γ ⊢[PRAAx] cell (rectQuotient q X Y m t) i j ≐ step q (cell X i j) (cell Y i j) := by
  refine (table_lookup body m t (pairT q (pairT X Y)) i j hi hj).eqTrans ?_
  simp only [body,subst_step,subst_cell,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  ipra_rw* [fst_pair,snd_pair] using [subst_cell,subst_step]

theorem rectQuotient_integer (q X Y m t : PTm n) : Γ ⊢[PRAAx] integerRect (rectQuotient q X Y m t) m t := by
  unfold integerRect integerRow
  ipra_enter [hi,hj] using [subst_rectQuotient,subst_cell,subst_denominatorOf]
  exact (denominatorOf_congr (rectQuotient_at _ _ _ _ _ _ _ hi hj)).eqTrans (step_integral _ _ _)

def quotient (q X Y m : PTm n) := rectQuotient q X Y m one

ipra_subst quotient [subst_rectQuotient]

theorem quotient_at (q X Y m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j one) :
    Γ ⊢[PRAAx] cell (quotient q X Y m) i j ≐ step q (cell X i j) (cell Y i j) :=
  rectQuotient_at q X Y m one i j hi hj

theorem quotient_integer (q X Y m : PTm n) : Γ ⊢[PRAAx] integerRect (quotient q X Y m) m one :=
  rectQuotient_integer q X Y m one

private def agree (q X Y m : PTm n) := Fm.all (lt (var 0) (Syn.shift m) ⟶
  digit (Syn.shift q) (cell (Syn.shift X) (var 0) zero) ≐
    digit (Syn.shift q) (cell (Syn.shift Y) (var 0) zero))

ipra_subst agree [Syn.subst_shift,Syn.shift_subst,subst_digit,subst_cell]

private theorem agree_at {j : PTm n} (eq : Γ ⊢[PRAAx] agree q X Y m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j one) :
    Γ ⊢[PRAAx] digit q (cell X i j) ≐ digit q (cell Y i j) := by
  have hz : Γ ⊢[PRAAx] j ≐ zero := le_antisymm (by ipra_le! with [hj]) (zero_le _)
  ipra_rw [hz] using [subst_digit,subst_cell]
  ipra_elim eq at i with [hi] using [agree,subst_cell,subst_digit]

theorem quotient_spec (hq : Γ ⊢[PRAAx] le one q) (ix : Γ ⊢[PRAAx] integerRect X m one)
    (iy : Γ ⊢[PRAAx] integerRect Y m one)
    (eq : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      digit (Syn.shift q) (cell (Syn.shift X) (var 0) zero) ≐
        digit (Syn.shift q) (cell (Syn.shift Y) (var 0) zero))) :
    Γ ⊢[PRAAx] integerRect (quotient q X Y m) m one ⋏
      matEq (matSub X Y m one) (scaleMat (natCode q) (quotient q X Y m) m one) m one := by
  refine .andI (quotient_integer _ _ _ _) ?_
  change Γ ⊢[PRAAx] agree q X Y m at eq
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [hq,ix,iy,eq] using [subst_agree,subst_integerRect,subst_cell,
    subst_rationalEq,subst_scaleMat,subst_natCode,subst_matSub,subst_quotient]
  have diff := digit_difference hq (integer_at ix hi hj) (integer_at iy hi hj) (agree_at eq hi hj)
  exact rationalEq_of_eq ((matSub_at _ _ _ _ _ _ hi hj).eqTrans
    (diff.eqTrans ((scaleMat_at _ _ _ _ _ _ hi hj).eqTrans
      (RationalAlgebra.multiply_congr (.eqRefl _) (quotient_at _ _ _ _ _ _ hi hj))).eqSymm))

#print axioms quotient_spec

end LeanProofs.IPRA.Analysis.RationalLatticeBox
