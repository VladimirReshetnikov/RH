import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLoewnerAndFischer
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNaturalScaling
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowSpaceSums

/-! # Operator bound for a sum of rectangular maps

If every map pulls G back to a form at most D, the sum of N maps
pulls G back to a form at most N² D. Bounding each mixed term by
the two diagonal terms avoids division and includes the empty sum. -/

set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalSumOperator

open_ipra

open GaussianRationalRowIndependence (transpose subst_transpose)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_add natCode_congr)
open RationalArithmetic (multiply)
open RationalBlockTriangular (matAdd subst_matAdd matAdd_congr_matEq zeroMat
  transpose_zeroMat matMul_zero_right matMul_zero_left matAdd_zero_left)
open RationalArgmin (rationalLE subst_rationalLE reflexive)
open RationalDivision (rationalEq_of_eq rationalEq_symm)
open RationalGramPullback (metricGram_congr_matEq)
open RationalOrderLaws (rationalLE_of_rationalEq rationalLE_add_nonneg)
open RationalPositiveDefiniteInverse (quadForm subst_quadForm)
open RationalGreedySubspaceSelection (matSum subst_matSum)
open RationalInnerInverse (matSum_zero_rect matSum_succ_rect)
open RationalLoewnerAndFischer (loewnerLe_refl loewnerLe_trans loewnerLe_congr_matEq
  loewnerLe_add loewnerLe_add_of_posSemiDef)
open RationalMatrixAlgebra
open RationalMatrixDistributivity (scaleMat_add)
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_congr_matEq scaleMat_scaleMat)
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram matSub)
open RationalNaturalScaling (scale_zero scale_succ scalar_add)
open RationalPositiveDefiniteEquivalence (loewnerLe subst_loewnerLe loewnerLe_at quadForm_matAdd_metric quadForm_congr_matEq posSemiDef subst_posSemiDef
  posSemiDef_metricGram posSemiDef_of_positivePivots)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2}
  {A B C D G H m s M N i y c : PTm n}

def mixed (G A B m s : PTm n) :=
  matAdd (matMul (matMul (transpose A m s) G s m m) B s m s)
    (matMul (matMul (transpose B m s) G s m m) A s m s) s s

ipra_subst mixed [subst_matAdd,subst_matMul,subst_transpose]

def eachBelow (F : PTm 2) (N y G D m s : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    loewnerLe (metricGram (Syn.shift G) (inst2 F (var 0) (Syn.shift y))
      (Syn.shift m) (Syn.shift s)) (Syn.shift D) (Syn.shift s))

ipra_subst eachBelow [Syn.subst_shift,Syn.shift_subst,subst_inst2,subst_loewnerLe,subst_metricGram]

def eachBound (F : PTm 2) (N y G H m s c : PTm n) :=
  eachBelow F N y G (scaleMat c H s s) m s

ipra_subst eachBound [subst_eachBelow,subst_scaleMat]

theorem eachBelow_at (h : Γ ⊢[PRAAx] eachBelow F N y G D m s) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] loewnerLe (metricGram G (inst2 F i y) m s) D s := by
  ipra_elim h at i with [hi] using [eachBelow,subst_loewnerLe,subst_metricGram,subst_inst2]

theorem eachBelow_prefix (h : Γ ⊢[PRAAx] eachBelow F N y G D m s) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] eachBelow F i y G D m s := by
  unfold eachBelow
  ipra_enter [hj] with [h,hi] using [subst_eachBelow,subst_loewnerLe,subst_metricGram,subst_inst2]
  exact eachBelow_at h (Order.lt_trans hj hi)

theorem mixed_le (g : Γ ⊢[PRAAx] posSemiDef G m)
    (ha : Γ ⊢[PRAAx] loewnerLe (metricGram G A m s) D s)
    (hb : Γ ⊢[PRAAx] loewnerLe (metricGram G B m s) D s) :
    Γ ⊢[PRAAx] loewnerLe (mixed G A B m s) (matAdd D D s s) s := by
  have step := loewnerLe_add_of_posSemiDef (mixed G A B m s)
    (posSemiDef_metricGram G (matSub A B m s) m s g)
  refine loewnerLe_trans (loewnerLe_congr_matEq (matEq_refl _ _ _) ?_ step) (loewnerLe_add ha hb)
  unfold mixed metricGram
  ipra_mat_expr

private theorem mixed_congr (G B : PTm n) (e : Γ ⊢[PRAAx] matEq A C m s) :
    Γ ⊢[PRAAx] matEq (mixed G A B m s) (mixed G C B m s) s s := by
  unfold mixed
  exact matAdd_congr_matEq (matMul_congr_left _ _ _ _ (matMul_congr_left _ _ _ _
    (RationalMatrixTranspose.transpose_congr_matEq e))) (matMul_congr_right _ _ _ _ e)

private theorem mixed_succ (B G : PTm n)
    (e : Γ ⊢[PRAAx] matEq C (matAdd A D m s) m s) :
    Γ ⊢[PRAAx] matEq (matAdd (mixed G A B m s) (mixed G D B m s) s s)
      (mixed G C B m s) s s := by
  refine matEq_trans ?_ (mixed_congr _ _ (matEq_symm e))
  unfold mixed
  ipra_mat_expr

private theorem change_at {v : PTm n}
    (ea : Γ ⊢[PRAAx] matEq A C s s) (eb : Γ ⊢[PRAAx] matEq B D s s)
    (ab : Γ ⊢[PRAAx] rationalLE (quadForm A v s) (quadForm B v s)) :
    Γ ⊢[PRAAx] rationalLE (quadForm C v s) (quadForm D v s) :=
  rationalLE_of_rationalEq (quadForm_congr_matEq ea) (quadForm_congr_matEq eb) ab

private theorem add_at {v : PTm n}
    (ab : Γ ⊢[PRAAx] rationalLE (quadForm A v s) (quadForm B v s))
    (cd : Γ ⊢[PRAAx] loewnerLe C D s) :
    Γ ⊢[PRAAx] rationalLE (quadForm (matAdd A C s s) v s) (quadForm (matAdd B D s s) v s) :=
  rationalLE_of_rationalEq (rationalEq_symm (quadForm_matAdd_metric _ _ _ _))
    (rationalEq_symm (quadForm_matAdd_metric _ _ _ _))
    (rationalLE_add_nonneg ab (loewnerLe_at cd))

theorem mixed_sum_at (v : PTm n) (hm : Γ ⊢[PRAAx] le m M) (hs : Γ ⊢[PRAAx] le s M)
    (g : Γ ⊢[PRAAx] posSemiDef G m) (h : Γ ⊢[PRAAx] eachBelow F N y G D m s)
    (hb : Γ ⊢[PRAAx] loewnerLe (metricGram G B m s) D s) :
    Γ ⊢[PRAAx] rationalLE (quadForm (mixed G (matSum F N y M) B m s) v s)
      (quadForm (scaleMat (natCode N) (matAdd D D s s) s s) v s) := by
  ipra_induct_upto N (le_QF _ _) using [subst_rationalLE,subst_quadForm,subst_mixed,
    subst_matSum,subst_natCode,subst_scaleMat]
  · refine change_at ?_ (matEq_symm (scale_zero _ _ _)) (reflexive (quadForm (zeroMat s s) v s))
    refine matEq_trans ?_ (mixed_congr _ _ (matEq_symm (matSum_zero_rect F y hm hs)))
    unfold mixed
    apply matEq_symm
    refine matEq_trans (matAdd_congr_matEq ?_ (matMul_zero_right _ _ _ _)) (matAdd_zero_left _ _ _)
    exact ipra_chain matEq_trans [matMul_congr_left _ _ _ _ (matMul_congr_left _ _ _ _
      (transpose_zeroMat _ _)), matMul_congr_left _ _ _ _ (matMul_zero_left _ _ _ _),
      matMul_zero_left _ _ _ _]
  · ipra_step [ih,hi] with [hm,hs,g,h,hb] using [subst_rationalLE,subst_quadForm,subst_loewnerLe,
      subst_mixed,subst_matSum,subst_natCode,subst_scaleMat,subst_matAdd,subst_posSemiDef,subst_eachBelow,subst_metricGram]
    exact change_at (mixed_succ _ _ (matSum_succ_rect F _ _ hm hs))
      (scale_succ _ _ _ _) (add_at ih (mixed_le g (eachBelow_at h hi) hb))

theorem mixed_sum (hm : Γ ⊢[PRAAx] le m M) (hs : Γ ⊢[PRAAx] le s M)
    (g : Γ ⊢[PRAAx] posSemiDef G m) (h : Γ ⊢[PRAAx] eachBelow F N y G D m s)
    (hb : Γ ⊢[PRAAx] loewnerLe (metricGram G B m s) D s) :
    Γ ⊢[PRAAx] loewnerLe (mixed G (matSum F N y M) B m s)
      (scaleMat (natCode N) (matAdd D D s s) s s) s := by
  unfold loewnerLe
  ipra_enter with [hm,hs,g,h,hb] using [subst_loewnerLe,subst_mixed,subst_matSum,subst_natCode,
    subst_scaleMat,subst_matAdd,subst_posSemiDef,subst_eachBelow,subst_metricGram,subst_quadForm]
  exact mixed_sum_at _ hm hs g h hb

private theorem scale_add (i j D s : PTm n) :
    Γ ⊢[PRAAx] matEq (matAdd (scaleMat (natCode i) D s s) (scaleMat (natCode j) D s s) s s)
      (scaleMat (natCode (i+j)) D s s) s s :=
  matEq_trans (scalar_add _ _ _ _ _)
    (scaleMat_congr_matEq (rationalEq_of_eq (natCode_add i j)) (matEq_refl _ _ _))

private theorem square_succ (i D s : PTm n) :
    Γ ⊢[PRAAx] matEq
      (matAdd (matAdd (scaleMat (natCode (i*i)) D s s)
        (scaleMat (natCode i) (matAdd D D s s) s s) s s) D s s)
      (scaleMat (natCode (succ i * succ i)) D s s) s s := by
  have h := matEq_trans (scaleMat_add (Γ := Γ) (natCode i) D D s s) (scale_add i i D s)
  have k := matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) h) (scale_add (i*i) (i+i) D s)
  refine matEq_trans (matAdd_congr_matEq k (matEq_refl _ _ _)) ?_
  refine matEq_trans (scale_succ _ _ _ _) (scaleMat_congr_matEq ?_ (matEq_refl _ _ _))
  exact rationalEq_of_eq (natCode_congr (by ipra_ring))

private theorem gram_succ (G : PTm n)
    (e : Γ ⊢[PRAAx] matEq C (matAdd A B m s) m s) :
    Γ ⊢[PRAAx] matEq (matAdd (matAdd (metricGram G A m s) (mixed G A B m s) s s)
      (metricGram G B m s) s s) (metricGram G C m s) s s := by
  refine matEq_trans ?_ (metricGram_congr_matEq (matEq_refl _ _ _) (matEq_symm e))
  unfold metricGram mixed
  ipra_mat_expr

theorem gram_sum_at (v : PTm n) (hm : Γ ⊢[PRAAx] le m M) (hs : Γ ⊢[PRAAx] le s M)
    (g : Γ ⊢[PRAAx] posSemiDef G m) (h : Γ ⊢[PRAAx] eachBelow F N y G D m s) :
    Γ ⊢[PRAAx] rationalLE (quadForm (metricGram G (matSum F N y M) m s) v s)
      (quadForm (scaleMat (natCode (N*N)) D s s) v s) := by
  ipra_induct_upto N (le_QF _ _) using [subst_rationalLE,subst_quadForm,subst_metricGram,
    subst_matSum,subst_natCode,subst_scaleMat,PTm.subst_mul]
  · ipra_rw [zero_mul] using [subst_rationalLE,subst_quadForm,subst_scaleMat,subst_natCode]
    refine change_at ?_ (matEq_symm (scale_zero _ _ _)) (reflexive (quadForm (zeroMat s s) v s))
    refine matEq_trans ?_ (metricGram_congr_matEq (matEq_refl _ _ _) (matEq_symm (matSum_zero_rect F y hm hs)))
    exact matEq_symm (matMul_zero_right _ _ _ _)
  · ipra_step [ih,hi] with [hm,hs,g,h] using [subst_rationalLE,subst_quadForm,subst_metricGram,subst_matSum,
      subst_natCode,subst_scaleMat,subst_posSemiDef,subst_eachBelow,PTm.subst_mul]
    have last := eachBelow_at h hi
    have mixedCap := mixed_sum hm hs g (eachBelow_prefix h hi) last
    exact change_at (gram_succ _ (matSum_succ_rect F _ _ hm hs)) (square_succ _ _ _)
      (add_at (add_at ih mixedCap) last)

theorem gram_sum (hm : Γ ⊢[PRAAx] le m M) (hs : Γ ⊢[PRAAx] le s M)
    (g : Γ ⊢[PRAAx] posSemiDef G m) (h : Γ ⊢[PRAAx] eachBelow F N y G D m s) :
    Γ ⊢[PRAAx] loewnerLe (metricGram G (matSum F N y M) m s)
      (scaleMat (natCode (N*N)) D s s) s := by
  unfold loewnerLe
  ipra_enter with [hm,hs,g,h] using [subst_metricGram,subst_matSum,subst_natCode,
    subst_scaleMat,subst_posSemiDef,subst_eachBelow,PTm.subst_mul,subst_quadForm]
  exact gram_sum_at _ hm hs g h

theorem sum_bound (hm : Γ ⊢[PRAAx] le m M) (hs : Γ ⊢[PRAAx] le s M)
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (h : Γ ⊢[PRAAx] eachBound F N y G H m s c) :
    Γ ⊢[PRAAx] loewnerLe (metricGram G (matSum F N y M) m s)
      (scaleMat (multiply (natCode (N*N)) c) H s s) s :=
  loewnerLe_congr_matEq (matEq_refl _ _ _) (scaleMat_scaleMat _ _ _ _ _)
    (gram_sum hm hs (posSemiDef_of_positivePivots _ _ gs gp) h)

#print axioms eachBelow_at
#print axioms eachBelow_prefix
#print axioms mixed_le
#print axioms mixed_sum_at
#print axioms mixed_sum
#print axioms gram_sum_at
#print axioms gram_sum
#print axioms sum_bound

end LeanProofs.IPRA.Analysis.RationalSumOperator
