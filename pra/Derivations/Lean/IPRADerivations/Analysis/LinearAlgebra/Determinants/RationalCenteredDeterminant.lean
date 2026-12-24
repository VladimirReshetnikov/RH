import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnDifferenceDet
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEmbeddedDistance
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalUnitFractionBound

/-! # A determinant estimate from differences between columns

If column zero has entries bounded by mJ, and every other column
differs from it by at most J in each entry, the determinant is bounded
by m(rJ)^r. Thus the larger bound contributes only one factor m. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.Analysis.RationalColumnDifference

open_ipra
open GaussianEuclideanDistanceName (fraction subst_fraction)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalL1 (scalarAbs)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (bound_congr)
open RationalArgmin (rationalLE)
open RationalDeterminantAction (det_bound)
open RationalDivision (subtract subst_subtract rationalEq_multiply_congr rationalEq_refl rationalEq_trans)
open RationalEmbeddedLength (column entries subst_column)
open RationalGaussianEmbedding (embed embed_congr embed_equal subst_embed bounded_abs_iff
  bounded_unit_fraction_iff)
open RationalMatrixAlgebra (matMul subst_matMul cell_congr determinant_matMul)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {S b r J m i j : PTm n}

def gap (S b j J : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift b) ⟶ bounded (embed (subtract
    (cell (Syn.shift S) (var 0) (Syn.shift j)) (cell (Syn.shift S) (var 0) zero))) (Syn.shift J) one)

def gaps (S b r J : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶ lt zero (var 0) ⟶ gap (Syn.shift S) (Syn.shift b) (var 0) (Syn.shift J))

ipra_subst gap [Syn.shift_subst,Syn.subst_shift,subst_bounded,subst_embed,subst_subtract,subst_cell]
ipra_subst gaps [Syn.shift_subst,Syn.subst_shift,subst_gap]

theorem gap_at (h : Γ ⊢[PRAAx] gaps S b r J) (hi : Γ ⊢[PRAAx] lt i b)
    (hj : Γ ⊢[PRAAx] lt j r) (pos : Γ ⊢[PRAAx] lt zero j) :
    Γ ⊢[PRAAx] bounded (embed (subtract (cell S i j) (cell S i zero))) J one := by
  have col : Γ ⊢[PRAAx] gap S b j J := by
    ipra_elim h at j with [hj,pos] using [gaps,subst_gap]
  ipra_elim col at i with [hi] using [gap,subst_bounded,subst_embed,subst_subtract,subst_cell]

private theorem bound_cell (hr : Γ ⊢[PRAAx] le one r) (hm : Γ ⊢[PRAAx] le one m)
    (first : Γ ⊢[PRAAx] column S b zero (m*J)) (rest : Γ ⊢[PRAAx] gaps S b r J)
    (hi : Γ ⊢[PRAAx] lt i b) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] bounded (embed (cell (matMul S (difference r (fraction one m)) b r r) i j)) J one := by
  have h0 : Γ ⊢[PRAAx] bounded (embed (cell S i zero)) (m*J) one := by
    ipra_elim first at i with [hi] using [column,subst_bounded,subst_embed,subst_cell]
  refine .orE (lt_or_eq_of_le (zero_le j)) ?_ ?_
  · have e := other_column S (fraction one m) hi.wk hr.wk hj.wk Prf.hyp0
    exact bound_congr (embed_equal _ _ e).eqSymm (.eqRefl _) (.eqRefl _)
      (gap_at rest.wk hi.wk hj.wk Prf.hyp0)
  · have e := (first_column S (fraction one m) hi hr).eqSymm.wk.eqTrans
      (cell_congr (j' := j) (.eqRefl _) (.eqRefl _) Prf.hyp0)
    exact bound_congr (embed_congr e) (.eqRefl _) (.eqRefl _)
      ((bounded_unit_fraction_iff _ _ hm).iffMpr h0).wk

theorem difference_entries (hr : Γ ⊢[PRAAx] le one r) (hm : Γ ⊢[PRAAx] le one m)
    (first : Γ ⊢[PRAAx] column S b zero (m*J)) (rest : Γ ⊢[PRAAx] gaps S b r J) :
    Γ ⊢[PRAAx] entries (matMul S (difference r (fraction one m)) b r r) b r J := by
  unfold entries column
  ipra_enter [hj,hi] with [hr,hm,first,rest] using [subst_le,subst_column,subst_gaps,
    subst_bounded,subst_embed,subst_cell,subst_matMul,subst_difference,subst_fraction]
  exact bound_cell hr hm first rest hi hj

theorem determinant_bound (hr : Γ ⊢[PRAAx] le one r) (hm : Γ ⊢[PRAAx] le one m)
    (first : Γ ⊢[PRAAx] column S r zero (m*J)) (rest : Γ ⊢[PRAAx] gaps S r r J) :
    Γ ⊢[PRAAx] rationalLE (scalarAbs (determinant S r)) (fraction (m*pw (r*J) r) one) := by
  have h := det_bound (le_refl r) (difference_entries hr hm first rest)
  have e := rationalEq_trans (determinant_matMul (Γ := Γ) S (difference r (fraction one m)) r)
    (rationalEq_multiply_congr (rationalEq_refl _) (determinant_difference _ hr))
  refine (bounded_abs_iff _ _ (le_refl one)).iffMp ((bounded_unit_fraction_iff _ _ hm).iffMp ?_)
  exact bound_congr (embed_equal _ _ e) (.eqRefl _) (.eqRefl _) h

#print axioms gap_at
#print axioms difference_entries
#print axioms determinant_bound

end LeanProofs.IPRA.Analysis.RationalColumnDifference
