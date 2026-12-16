import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedInner

/-! # The cross Gram matrix of two finite operator families -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open RationalMatrixAlgebra
open RationalBlockTriangular (matAdd matMul_zero_right)
open RationalMetricTraceInequalities (hsInner hsNormSq subst_hsInner subst_hsNormSq
  hsInner_congr_matEq hsInner_add_right hsInner_scale_right hsInner_symm)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots
  symmetric_positive_nonzero)
open RationalMatrixTraceAndProjectors (matTrace matTrace_zero matTrace_congr_matEq matTrace_mul_cyclic)
open RationalArgmin (rationalEq rationalLE subst_rationalEq rationalLE_congr)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (add_congr multiply_congr)
open RationalDivision (rationalEq_of_eq rationalEq_refl rationalEq_symm rationalEq_trans)
open RationalGreedySubspaceSelection (matSum matSum_zero matSum_succ subst_matSum)
open RationalMatrixAverages (weighted weightedBody weighted_at data subst_data subst_weighted)
open RationalFiniteSum (sum subst_sum sum_succ sum_ext termwiseEq subst_term)
open private sum_zero_eq_scalarZero from
  IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPositiveDefiniteInverse

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalRowSpanGaussianEmbedding (column_body_at)
open GaussianRationalRowSpan (subst_columnData)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalDivision (multiply_rationalEq_congr)
open RationalSymmetricFactorization (symmetric_at)

def crossBody (X Y : PTm 2) : PTm 3 :=
  let gh := fstT (var 2)
  let xy := fstT (sndT (var 2))
  let s := sndT (sndT (var 2))
  hsInner (fstT gh) (sndT gh) (inst2 X (var 0) (fstT xy)) (inst2 Y (var 1) (sndT xy)) s s

def cross (X Y : PTm 2) (G H s N x y : PTm n) :=
  table (crossBody X Y) N N (pairT (pairT G H) (pairT (pairT x y) s))

ipra_subst cross [subst_table,subst_pairT]

theorem cross_at (X Y : PTm 2) (G H s x y : PTm n) {N i j : PTm n}
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (cross X Y G H s N x y) i j ≐ hsInner G H (inst2 X i x) (inst2 Y j y) s s := by
  unfold cross
  refine (table_lookup _ _ _ _ _ _ hi hj).eqTrans ?_
  have third (d : PTm n) : ![i,j,d] (2 : Fin 3) = d := rfl
  simp only [crossBody,subst_hsInner,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,third,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [subst_hsInner,subst_inst2]

def rowBody : PTm 2 := cell (fstT (var 1)) (sndT (var 1)) (var 0)

theorem row_at (M i j : PTm n) :
    Γ ⊢[PRAAx] inst2 rowBody j (pairT M i) ≐ cell M i j := by
  ipra_eval [rowBody,subst_cell]

def mix (X : PTm 2) (M s N x i : PTm n) :=
  weighted rowBody X N (pairT M i) x s

ipra_subst mix [subst_weighted,subst_pairT]

def mixes (X Y : PTm 2) (M s N x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    matEq (inst2 Y (var 0) (Syn.shift y))
      (mix X (Syn.shift M) (Syn.shift s) (Syn.shift N) (Syn.shift x) (var 0))
        (Syn.shift s) (Syn.shift s))

ipra_subst mixes [Syn.shift_subst,Syn.subst_shift]

theorem mix_at {X Y : PTm 2} {M s N x y i : PTm n}
    (h : Γ ⊢[PRAAx] mixes X Y M s N x y) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] matEq (inst2 Y i y) (mix X M s N x i) s s := by
  ipra_elim h at i with [hi] using [mixes,subst_matEq,subst_inst2,subst_mix]

#print axioms cross_at

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
