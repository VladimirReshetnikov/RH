import IPRADerivations.Analysis.LinearAlgebra.Determinants.SpecialMatrices.GaussianScalarListedDiagonal
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDiagonalOrder
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScaledGramOrder
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRealBasis
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSchurProductAndOppenheim
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianRealPart

/-! # Scalar bounds for real Gaussian diagonals

A real diagonal acts on two identical rational coordinates. An upper
bound on each listed real part therefore bounds its realification in
Loewner order, with no dimension factor or positivity assumption.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.GaussianScalarListedDiagonal

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianMatrixEnergy (realified parts columnParts realified_of_parts)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (delta)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left)
open RationalArgmin (rationalLE subst_rationalLE subst_rationalEq)
open RationalBlockTriangular (zeroMat subst_zeroMat zeroMat_at matAdd_congr_matEq matAdd_zero_right)
open RationalDeterminantOrder (diagLe scale_diagonal loewner_of_diagonal)
open RationalDivision (rationalEq_of_eq rationalEq_symm rationalEq_trans rationalEq_recode
  rationalEq_multiply_one_right rationalEq_refl)
open RationalGaussianEmbedding (axis subst_axis axis_congr axis_roundtrip axis_multiply
  axis_one axis_zero subst_scalarZero)
open RationalGaussianProduct (project project_at subst_project)
open RationalIdentityMetric (sym pivots)
open RationalKroneckerProduct (matKron_id matKron_scale_left matKron_zero_left)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_at scaleMat_congr_matEq)
open RationalLocalSmith (isDiagMat isDiagMat_identityMat)
open RationalLoewnerAndFischer (loewnerLe_congr_matEq)
open RationalMatrixAlgebra
open RationalOrderLaws (rationalLE_of_rationalEq_left rationalLE_of_rationalEq_right)
open RationalPositiveDefiniteEquivalence (loewnerLe posSemiDef_of_positivePivots symmetric_of_isDiagMat)
open RationalSchurProductAndOppenheim (loewnerLe_matKron_left)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L R m i j : PTm n}

def realList (L m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ axis (entry (Syn.shift L) (var 0)))

def upperList (L m R : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    rationalLE (fstT (entry (Syn.shift L) (var 0))) (Syn.shift R))

ipra_subst realList [subst_axis,subst_entry]
ipra_subst upperList [subst_rationalLE,subst_fstT,subst_entry]

theorem realList_at (h : Γ ⊢[PRAAx] realList L m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] axis (entry L i) := by
  ipra_elim h at i with [hi] using [realList,subst_axis,subst_entry]

theorem upperList_at (h : Γ ⊢[PRAAx] upperList L m R) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] rationalLE (fstT (entry L i)) R := by
  ipra_elim h at i with [hi] using [upperList,subst_rationalLE,subst_fstT,subst_entry]

theorem real_parts (h : Γ ⊢[PRAAx] realList L m) :
    Γ ⊢[PRAAx] parts (diagonal L m) (project (diagonal L m) m m) (zeroMat m m) m m := by
  unfold parts columnParts
  ipra_enter [hj,hi] with [h] using [subst_realList,subst_rationalEq,subst_cell,subst_diagonal,
    subst_project,subst_zeroMat,subst_fstT,subst_sndT]
  ipra_scope [j,i] sh Δ shifting [L,m]
  have d : Δ ⊢[PRAAx] axis (delta i j) := by
    ipra_cases eq_or_ne i j as [e,ne]
    · exact axis_congr (delta_equal _ _ e).eqSymm axis_one
    · exact axis_congr (delta_unequal _ _ ne).eqSymm axis_zero
  have a := axis_congr (cell_at L' m' i j hi hj).eqSymm
    (axis_multiply _ _ d (realList_at h hi))
  exact .andI (rationalEq_of_eq (project_at _ hi hj))
    (rationalEq_trans (rationalEq_of_eq (zeroMat_at _ _ _ _ hi hj)) (rationalEq_symm a))

theorem diagonal_project (L m : PTm n) :
    Γ ⊢[PRAAx] isDiagMat (project (diagonal L m) m m) m := by
  unfold isDiagMat
  ipra_enter [hi,hj,ne] using [subst_rationalEq,subst_cell,subst_project,subst_diagonal,subst_scalarZero]
  ipra_scope [i,j] sh Δ shifting [L,m]
  have e := (cell_at L' m' i j hi hj).eqTrans
    ((qmul_congr (delta_unequal _ _ ne) (.eqRefl _)).eqTrans (qmul_zero_left _))
  exact rationalEq_of_eq ((project_at _ hi hj).eqTrans
    ((congrFst e).eqTrans RationalGaussianRealPart.real_zero))

theorem project_le (h : Γ ⊢[PRAAx] realList L m) (b : Γ ⊢[PRAAx] upperList L m R) :
    Γ ⊢[PRAAx] diagLe (project (diagonal L m) m m) (scaleMat R (identityMat m) m m) m := by
  unfold diagLe
  ipra_enter [hi] with [h,b] using [subst_realList,subst_upperList,subst_rationalLE,subst_cell,
    subst_project,subst_diagonal,subst_scaleMat,subst_identityMat]
  ipra_scope i sh Δ shifting [L,m,R]
  have e := (diagonal_at L' m' i hi).eqTrans (axis_roundtrip _ (realList_at h hi))
  have x := (project_at _ hi hi).eqTrans ((congrFst e).eqTrans (fst_pair _ _))
  have y := (scaleMat_at R' _ _ _ _ _ hi hi).eqTrans
    (RationalAlgebra.multiply_congr (.eqRefl _) (identityMat_diag _ _ _ hi hi (.eqRefl _)))
  exact rationalLE_of_rationalEq_left (rationalEq_symm
    (rationalEq_trans (rationalEq_of_eq x) (rationalEq_recode _)))
    (rationalLE_of_rationalEq_right (rationalEq_symm
      (rationalEq_trans (rationalEq_of_eq y) (rationalEq_multiply_one_right _))) (upperList_at b hi))

theorem realified_le (h : Γ ⊢[PRAAx] realList L m) (b : Γ ⊢[PRAAx] upperList L m R) :
    Γ ⊢[PRAAx] loewnerLe (realified (diagonal L m) m m)
      (scaleMat R (identityMat (m*two)) (m*two) (m*two)) (m*two) := by
  have hd := diagonal_project (Γ := Γ) L m
  have hs := scale_diagonal R (isDiagMat_identityMat (Γ := Γ) m)
  have le := loewner_of_diagonal hd hs (project_le h b)
  have bound := loewnerLe_matKron_left _ _ _ m two (symmetric_of_isDiagMat _ _ hd)
    (symmetric_of_isDiagMat _ _ hs) (sym two)
    (posSemiDef_of_positivePivots _ _ (sym two) (pivots two)) le
  refine loewnerLe_congr_matEq (matEq_symm ?_) ?_ bound
  · exact matEq_trans (realified_of_parts (real_parts h))
      (matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) (matKron_zero_left _ _ _ _ _))
        (matAdd_zero_right _ _ _))
  exact matEq_trans (matKron_scale_left _ _ _ _ _ _ _)
    (scaleMat_congr_matEq (rationalEq_refl R) (matKron_id m two))

#print axioms subst_realList
#print axioms subst_upperList
#print axioms realList_at
#print axioms upperList_at
#print axioms real_parts
#print axioms diagonal_project
#print axioms project_le
#print axioms realified_le

end LeanProofs.IPRA.Analysis.GaussianScalarListedDiagonal
