import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixScaling
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnComposition
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalScalarComposition

/-! # Rational dilation and composition

Lifting a scaled table gives the action of a scalar diagonal. Multiplying
by one canonicalizes rational entries and leaves their lifts unchanged.
This also works when only the first column is retained.
-/

set_option autoImplicit false
set_option maxHeartbeats 200000

namespace LeanProofs.IPRA.Analysis.RationalMatrixDilation

open_ipra
open LeanProofs.IPRA.Foundations.Table (cell subst_cell table)
open GaussianPolynomialDeterminantTerms (one_mul_canonical)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianScalarDiagonalDeterminant (diagonal subst_diagonal)
open RationalArithmetic (multiply subst_multiply)
open RationalColumnComposition (first equal)
open RationalGaussianEmbedding (embed embed_congr embed_multiply embed_one embed_canonical
  scalarOne subst_embed subst_scalarOne)
open RationalMatrixScaling (dilate subst_dilate dilate_entry)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open RationalSquareComposition (same sameRow lift mul assoc trans symm compose refl subst_lift subst_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scaleMatrix (c m : PTm n) := diagonal (embed c) m m
ipra_subst scaleMatrix [subst_diagonal, subst_embed]

theorem dilate_lift (c U m : PTm n) :
    Γ ⊢[PRAAx] same (lift (dilate c U m) m) (mul (scaleMatrix c m) (lift U m) m) m := by
  unfold same sameRow
  ipra_enter [hi,hj] using [subst_dilate,subst_lift,subst_mul,subst_scaleMatrix]
  ipra_scope [i,j] sh Δ shifting [c,U,m]
  have a := (matrix_lookup U' m' m' i j hi hj).eqSymm
  refine (matrix_lookup _ _ _ _ _ hi hj).eqTrans ((embed_congr (dilate_entry _ _ _ _ _ hi hj)).eqTrans ?_)
  exact (embed_multiply _ _).eqTrans ((qmul_congr (.eqRefl _) a).eqTrans
    (RationalScalarComposition.left (embed c') (lift U' m') m' i j hi hj).eqSymm)

theorem commute_scale (A c X m : PTm n) :
    Γ ⊢[PRAAx] same (mul A (mul (scaleMatrix c m) X m) m)
      (mul (scaleMatrix c m) (mul A X m) m) m := by
  let D := scaleMatrix c m
  have a := symm (assoc (Γ := Γ) A D X m)
  have b := compose (symm (RationalScalarComposition.commute (Γ := Γ) (embed c) A m)) (refl X m)
  have d := assoc (Γ := Γ) D A X m
  exact trans (trans a b) d

theorem scaled_coordinates (B c T m : PTm n) :
    Γ ⊢[PRAAx] same (mul (lift B m) (lift (dilate c T m) m) m)
      (mul (scaleMatrix c m) (mul (lift B m) (lift T m) m) m) m := by
  have a := compose (refl (lift B m) m) (dilate_lift (Γ := Γ) c T m)
  exact trans a (commute_scale (lift B m) c (lift T m) m)

/-- Normalization by one preserves an entry after lifting, even if
the original rational code was not canonical. -/
theorem normalized_entry {A B m i j : PTm n} (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j m)
    (h : Γ ⊢[PRAAx] cell B i j ≐ multiply scalarOne (cell A i j)) :
    Γ ⊢[PRAAx] cell (lift A m) i j ≐ cell (lift B m) i j := by
  have e := (embed_congr h).eqTrans (embed_multiply _ _)
  have k := e.eqTrans ((qmul_congr embed_one (.eqRefl _)).eqTrans
    (one_mul_canonical _ (embed_canonical _)))
  exact (matrix_lookup _ _ _ _ _ hi hj).eqTrans (k.eqSymm.eqTrans (matrix_lookup _ _ _ _ _ hi hj).eqSymm)

theorem dilate_one (A m : PTm n) :
    Γ ⊢[PRAAx] same (lift A m) (lift (dilate scalarOne A m) m) m := by
  unfold same sameRow
  ipra_enter [hi, hj] using [subst_lift, subst_dilate, subst_scalarOne]
  exact normalized_entry hi hj (dilate_entry _ _ _ _ _ hi hj)

def seedBody : PTm 3 := multiply scalarOne (cell (var 2) (var 0) zero)

/-- Fill every column with a normalized copy of the first column of `A`. -/
def repeatFirst (A m : PTm n) := table seedBody m m A
ipra_subst repeatFirst

theorem repeatFirst_at (A m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (repeatFirst A m) i j ≐ multiply scalarOne (cell A i zero) := by
  ipra_table hi hj [seedBody, subst_multiply, subst_cell, subst_scalarOne]

theorem first_repeatFirst (A m : PTm n) :
    Γ ⊢[PRAAx] first (lift A m) (lift (repeatFirst A m) m) m := by
  unfold first equal
  ipra_enter [hi] using [subst_repeatFirst, subst_lift]
  have hm := le_trans (Common.one_le_succ _) hi
  exact normalized_entry hi hm (repeatFirst_at _ _ _ _ hi hm)

#print axioms scaled_coordinates
#print axioms dilate_one
#print axioms first_repeatFirst

end LeanProofs.IPRA.Analysis.RationalMatrixDilation
