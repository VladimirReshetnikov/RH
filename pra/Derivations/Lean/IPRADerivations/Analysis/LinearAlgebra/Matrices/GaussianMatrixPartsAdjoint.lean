import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixPartsProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixOperations
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFullRows

/-! # Conjugate transpose and subtraction in rational coordinates -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalConjugation (point)
open GaussianRationalMetric (qsub)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open RationalAlgebra (add_congr)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (negative)
open RationalBlockTriangular (zeroMat subst_zeroMat zeroMat_at matNeg matNeg_at subst_matNeg)
open RationalDivision (subtract add_zero_left rationalEq_of_eq rationalEq_trans rationalEq_symm
  rationalEq_recode rationalEq_add_congr rationalEq_negative_congr)
open RationalGaussianEmbedding (scalarZero embed_zero)
open RationalGaussianRealPart (real_zero)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matSub_at subst_matSub)
open private identity_entry from IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFullRows

variable {n : ℕ} {Γ : List (Fm PTm n)} {T U A B C D m s i j : PTm n}

theorem parts_congr (h : Γ ⊢[PRAAx] parts T A B m s)
    (ac : Γ ⊢[PRAAx] matEq A C m s) (bd : Γ ⊢[PRAAx] matEq B D m s) :
    Γ ⊢[PRAAx] parts T C D m s := by
  unfold parts columnParts
  ipra_enter [hj,hi] with [h,ac,bd] using [subst_rationalEq,subst_cell,subst_fstT,subst_sndT,
    subst_parts,subst_matEq]
  have e := parts_at h hi hj
  exact .andI (rationalEq_trans (rationalEq_symm (matEq_at ac hi hj)) e.andE₁)
    (rationalEq_trans (rationalEq_symm (matEq_at bd hi hj)) e.andE₂)

theorem parts_id (s : PTm n) :
    Γ ⊢[PRAAx] parts (SpreadCodedMatrixAlgebra.matId s) (identityMat s) (zeroMat s s) s s := by
  unfold parts columnParts
  ipra_enter [hj,hi] using [subst_rationalEq,subst_cell,subst_fstT,subst_sndT,
    SpreadCodedMatrixAlgebra.subst_matId,subst_identityMat,subst_zeroMat]
  have e := (SpreadCodedMatrixAlgebra.matId_at _ _ _ hi hj).eqTrans (identity_entry hi hj).eqSymm
  exact .andI (rationalEq_symm (rationalEq_trans
    (rationalEq_of_eq ((congrFst e).eqTrans (fst_pair _ _))) (rationalEq_recode _)))
    (rationalEq_of_eq ((zeroMat_at _ _ _ _ hi hj).eqTrans
      ((congrSnd e).eqTrans (snd_pair _ _)).eqSymm))

private theorem point_parts (z : PTm n) :
    Γ ⊢[PRAAx] rationalEq (fstT (point z)) (fstT z) ⋏
      rationalEq (sndT (point z)) (negative (sndT z)) := by
  have iz := (congrSnd (embed_zero (Γ := Γ))).eqSymm.eqTrans (snd_pair _ _)
  refine .andI ?_ ?_
  · exact rationalEq_trans (rationalEq_of_eq ((fst_pair _ _).eqTrans
      ((add_congr real_zero (fst_pair _ _)).eqTrans (add_zero_left _)))) (rationalEq_recode _)
  · exact rationalEq_trans (rationalEq_of_eq ((snd_pair _ _).eqTrans
      ((add_congr iz (snd_pair _ _)).eqTrans (add_zero_left _)))) (rationalEq_recode _)

private theorem adjoint_cell (h : Γ ⊢[PRAAx] parts T A B m s)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j s) :
    let z := cell (SpreadOrthogonalProjector.adjoint T m s) j i
    Γ ⊢[PRAAx] rationalEq (cell (transpose A m s) j i) (fstT z) ⋏
      rationalEq (cell (matNeg (transpose B m s) s m) j i) (sndT z) := by
  have l := parts_at h hi hj
  have e := SpreadOrthogonalProjector.adjoint_at T m s i j hi hj
  have p := point_parts (Γ := Γ) (cell T i j)
  have x := rationalEq_trans (rationalEq_of_eq (transpose_lookup _ _ _ _ _ hj hi)) l.andE₁
  have y := rationalEq_trans (rationalEq_of_eq (transpose_lookup _ _ _ _ _ hj hi)) l.andE₂
  exact .andI (rationalEq_trans x (rationalEq_symm
    (rationalEq_trans (rationalEq_of_eq (congrFst e)) p.andE₁)))
    (rationalEq_trans (rationalEq_of_eq (matNeg_at _ _ _ _ _ hj hi))
      (rationalEq_trans (rationalEq_negative_congr y) (rationalEq_symm
        (rationalEq_trans (rationalEq_of_eq (congrSnd e)) p.andE₂))))

theorem parts_adjoint (h : Γ ⊢[PRAAx] parts T A B m s) :
    Γ ⊢[PRAAx] parts (SpreadOrthogonalProjector.adjoint T m s)
      (transpose A m s) (matNeg (transpose B m s) s m) s m := by
  unfold parts columnParts
  ipra_enter [hi,hj] with [h] using [subst_rationalEq,subst_cell,subst_fstT,subst_sndT,
    SpreadOrthogonalProjector.subst_adjoint,subst_transpose,subst_matNeg,subst_parts]
  exact adjoint_cell h hi hj

private theorem sub_parts (z w : PTm n) :
    Γ ⊢[PRAAx] fstT (qsub z w) ≐ subtract (fstT z) (fstT w) ⋏
      sndT (qsub z w) ≐ subtract (sndT z) (sndT w) :=
  .andI ((fst_pair _ _).eqTrans (add_congr (.eqRefl _) (fst_pair _ _)))
    ((snd_pair _ _).eqTrans (add_congr (.eqRefl _) (snd_pair _ _)))

private theorem sub_cell (l : Γ ⊢[PRAAx] parts T A B m s) (r : Γ ⊢[PRAAx] parts U C D m s)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j s) :
    let z := cell (SpreadCodedMatrixAlgebra.matSub T U m s) i j
    Γ ⊢[PRAAx] rationalEq (cell (matSub A C m s) i j) (fstT z) ⋏
      rationalEq (cell (matSub B D m s) i j) (sndT z) := by
  have a := parts_at l hi hj
  have b := parts_at r hi hj
  have e := SpreadCodedMatrixAlgebra.matSub_at T U m s i j hi hj
  have p := sub_parts (Γ := Γ) (cell T i j) (cell U i j)
  exact .andI (rationalEq_trans (rationalEq_of_eq (matSub_at A C m s i j hi hj))
      (rationalEq_trans (rationalEq_add_congr a.andE₁ (rationalEq_negative_congr b.andE₁))
        (rationalEq_of_eq ((congrFst e).eqTrans p.andE₁).eqSymm)))
    (rationalEq_trans (rationalEq_of_eq (matSub_at B D m s i j hi hj))
      (rationalEq_trans (rationalEq_add_congr a.andE₂ (rationalEq_negative_congr b.andE₂))
        (rationalEq_of_eq ((congrSnd e).eqTrans p.andE₂).eqSymm)))

theorem parts_sub (l : Γ ⊢[PRAAx] parts T A B m s) (r : Γ ⊢[PRAAx] parts U C D m s) :
    Γ ⊢[PRAAx] parts (SpreadCodedMatrixAlgebra.matSub T U m s) (matSub A C m s) (matSub B D m s) m s := by
  unfold parts columnParts
  ipra_enter [hj,hi] with [l,r] using [subst_rationalEq,subst_cell,subst_fstT,subst_sndT,
    SpreadCodedMatrixAlgebra.subst_matSub,subst_matSub,subst_parts]
  exact sub_cell l r hi hj

#print axioms parts_adjoint
#print axioms parts_sub
#print axioms parts_id

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
