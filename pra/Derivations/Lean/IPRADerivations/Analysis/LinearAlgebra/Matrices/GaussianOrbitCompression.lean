import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianOrbitMoment
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRotationMatrices

/-! # The Gaussian compression W* G U W

A Gaussian source map W has rational coordinates X and Y.
The action U and the ambient metric G are rational. Computing
the compression in Gaussian arithmetic gives the tables used in
the second moment test for the realified orbit. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadOrthogonalProjector (adjoint subst_adjoint)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalLE subst_rationalEq)
open RationalArithmetic (multiply)
open RationalBlockTriangular (zeroMat zeroMat_at subst_zeroMat matMul_zero_left matAdd_congr_matEq
  matAdd_zero_right)
open RationalDivision (rationalEq_of_eq rationalEq_recode rationalEq_symm rationalEq_trans)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub_congr_matEq matSub_zero_right)
open RationalMetricTraceInequalities (rectMetricAdjoint)
open RationalProjectedEnergy (repeatAction repeatData singleBound)
open RationalRealification (realify doubleMetric)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix matrix_lookup)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {W G X Y m s N u b v : PTm n} {U : PTm 2}

theorem parts_matrix (A m k : PTm n) :
    Γ ⊢[PRAAx] parts (matrix A m k) A (zeroMat m k) m k := by
  unfold parts columnParts
  ipra_enter [hj,hi] using [subst_rationalEq,subst_cell,subst_fstT,subst_sndT,subst_matrix,subst_zeroMat]
  ipra_scope i sh Δ
  have e := matrix_lookup (Γ := Δ) (sh (Syn.shift A)) _ _ _ _ hi hj
  exact .andI (rationalEq_symm (rationalEq_trans (rationalEq_of_eq
    ((congrFst e).eqTrans (fst_pair _ _))) (rationalEq_recode _)))
    (rationalEq_of_eq ((zeroMat_at _ _ _ _ hi hj).eqTrans ((congrSnd e).eqTrans (snd_pair _ _)).eqSymm))

theorem parts_real_action (A k : PTm n) (h : Γ ⊢[PRAAx] parts W X Y m s) :
    Γ ⊢[PRAAx] parts (rightMap (matrix A k m) W k m s)
      (matMul A X k m s) (matMul A Y k m s) k s := by
  refine parts_congr (parts_product (parts_matrix A k m) h) ?_ ?_
  · exact matEq_trans (matSub_congr_matEq (matEq_refl _ _ _) (matMul_zero_left _ _ _ _))
      (matSub_zero_right _ _ _)
  · exact matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) (matMul_zero_left _ _ _ _))
      (matAdd_zero_right _ _ _)

private theorem insert_metric (G A V m s : PTm n) :
    Γ ⊢[PRAAx] matEq
      (matMul (rectMetricAdjoint (identityMat m) (identityMat s) A m s) (matMul G V m m s) s m s)
      (matMul (rectMetricAdjoint G (identityMat s) A m s) V s m s) s s :=
  matEq_trans (matMul_congr_left _ _ _ _ (matMul_id_right _ _ _))
    (matEq_symm (matMul_assoc _ _ _ _ _ _ _))

def compressed (G W U m s : PTm n) :=
  rightMap (adjoint W m s)
    (rightMap (matrix G m m) (rightMap (matrix U m m) W m m s) m m s) s m s

ipra_subst compressed [subst_rightMap,subst_adjoint,subst_matrix]

theorem compressed_parts (G U : PTm n) (h : Γ ⊢[PRAAx] parts W X Y m s) :
    Γ ⊢[PRAAx] compressionParts (compressed G W U m s) G X Y U m s := by
  have r := parts_real_action G m (parts_real_action U m h)
  exact parts_congr (parts_adjoint_product h r)
    (matAdd_congr_matEq (insert_metric _ _ _ _ _) (insert_metric _ _ _ _ _))
    (matSub_congr_matEq (insert_metric _ _ _ _ _) (insert_metric _ _ _ _ _))

def orbitData (G W m s u : PTm n) := pairT (pairT G W) (pairT (pairT m s) u)

def compressions (U : PTm 2) : PTm 2 :=
  let gw := fstT (var 1)
  let ms := fstT (sndT (var 1))
  compressed (fstT gw) (sndT gw) (inst2 U (var 0) (sndT (sndT (var 1)))) (fstT ms) (sndT ms)

ipra_subst orbitData

theorem compressions_at (U : PTm 2) (G W m s u i : PTm n) :
    Γ ⊢[PRAAx] inst2 (compressions U) i (orbitData G W m s u) ≐
      compressed G W (inst2 U i u) m s := by
  change Γ ⊢[PRAAx] Syn.subst ![i,orbitData G W m s u] (compressions U) ≐ _
  simp only [compressions,subst_compressed,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [orbitData,subst_compressed,subst_inst2]

theorem orbit_of_parts (U : PTm 2) (G N u : PTm n) (h : Γ ⊢[PRAAx] parts W X Y m s) :
    Γ ⊢[PRAAx] orbitParts (compressions U) U G X Y N m s (orbitData G W m s u) u := by
  unfold orbitParts
  ipra_enter [_hi] with [h] using [subst_compressionParts,subst_inst2,subst_orbitData,subst_parts]
  ipra_rw [compressions_at _ _ _ _ _ _ _] using [subst_compressionParts]
  exact compressed_parts _ _ h

theorem singleBound_of_compressions (gs : Γ ⊢[PRAAx] symmetric G m)
    (gp : Γ ⊢[PRAAx] positivePivots G m) (hn : Γ ⊢[PRAAx] le one N)
    (h : Γ ⊢[PRAAx] parts W X Y m s)
    (bound : Γ ⊢[PRAAx] rationalLE (multiply (natCode (v * pw b (num 4)))
      (secondMoment (compressions U) s N (orbitData G W m s u))) (natCode (N*((pw b (num 4) + num 9)*s*s)))) :
    Γ ⊢[PRAAx] singleBound (repeatAction U) (doubleMetric G m) (doubleMetric (identityMat s) s)
      (realify X Y m s) N (m*two) (s*two) (v*two) b (repeatData m two u) :=
  singleBound_of_moment gs gp hn (orbit_of_parts U G N u h) bound

#print axioms compressed_parts
#print axioms orbit_of_parts
#print axioms singleBound_of_compressions

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
