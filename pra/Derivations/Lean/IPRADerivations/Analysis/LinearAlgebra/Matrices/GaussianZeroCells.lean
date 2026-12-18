import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixEntryBounds
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianTranslationCaps
import IPRADerivations.Analysis.Polynomials.Coefficients.Norms.GaussianCoefficientNormOrder

/-! # Vanishing Gaussian matrices and residuals

Work with the canonical zero code at each entry. Only the entries
inside the given rectangle are constrained. -/

set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedMatrixAlgebra (matSub matSub_at subst_matSub)
open GaussianCoefficientNormOrder (qsub_self)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qzero subst_qzero)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData scalar_body_at subst_scalarData
  sum_zero_of_terms zeroTerms)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right qsub_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M N m s k i j A B : PTm n}

def zeroCells (M m s : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ Fm.all (lt (var 0) (Syn.shift (Syn.shift s)) ⟶
    cell (Syn.shift (Syn.shift M)) (var 1) (var 0) ≐ qzero))

ipra_subst zeroCells [Syn.shift_subst,Syn.subst_shift,subst_cell,subst_qzero]

theorem zeroCells_at (h : Γ ⊢[PRAAx] zeroCells M m s)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] cell M i j ≐ qzero := by
  have row : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift s) ⟶
      cell (Syn.shift M) (Syn.shift i) (var 0) ≐ qzero) := by
    ipra_elim h at i with [hi] using [zeroCells,subst_cell,subst_qzero,
      Syn.subst_shift,Syn.shift_subst,Syn.shift,Syn.subst_subst,Syn.inst_succ,Syn.subst_id]
  ipra_elim row at j with [hj] using [subst_cell,subst_qzero]

theorem sub_zeroCells (h : Γ ⊢[PRAAx] zeroCells M m s) (g : Γ ⊢[PRAAx] zeroCells N m s) :
    Γ ⊢[PRAAx] zeroCells (matSub M N m s) m s := by
  unfold zeroCells
  ipra_enter [hi,hj] with [h,g] using [subst_cell,subst_qzero,subst_zeroCells,subst_matSub]
  exact (matSub_at _ _ _ _ _ _ hi hj).eqTrans
    ((qsub_congr (zeroCells_at h hi hj) (zeroCells_at g hi hj)).eqTrans (qsub_self _))

theorem sub_self_zeroCells (M m s : PTm n) :
    Γ ⊢[PRAAx] zeroCells (matSub M M m s) m s := by
  unfold zeroCells
  ipra_enter [hi,hj] using [subst_cell,subst_qzero,subst_matSub]
  exact (matSub_at _ _ _ _ _ _ hi hj).eqTrans (qsub_self _)

theorem product_zeroCells (V m : PTm n) (h : Γ ⊢[PRAAx] zeroCells M k s) :
    Γ ⊢[PRAAx] zeroCells (rightMap V M m k s) m s := by
  unfold zeroCells
  ipra_enter [hi,hj] with [h] using [subst_cell,subst_qzero,subst_zeroCells,subst_rightMap]
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans (sum_zero_of_terms _ _ _ ?_)
  unfold zeroTerms
  ipra_enter [ht] with [hj,h] using [subst_inst2,subst_scalarData,subst_qzero,subst_zeroCells]
  exact (scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr (.eqRefl _) (zeroCells_at h ht hj)).eqTrans (qmul_zero_right _))

theorem residual_zeroCells (V : PTm n)
    (h : Γ ⊢[PRAAx] zeroCells M s s) (g : Γ ⊢[PRAAx] zeroCells N s s) :
    Γ ⊢[PRAAx] zeroCells (residual V M N s) s s :=
  sub_zeroCells (product_zeroCells V s h) g

private theorem bounded_zero (A B : PTm n) (hb : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] bounded qzero A B := by
  ipra_bound_arith with [hb]

theorem radius_zeroCells (A : PTm n) (hb : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] zeroCells M m s) :
    Γ ⊢[PRAAx] radius M m s A B := by
  unfold radius columnRadius
  ipra_enter [hj,hi] with [h,hb] using [subst_bounded,subst_cell,subst_zeroCells]
  ipra_rw [zeroCells_at h hi hj] using [subst_bounded,subst_qzero]
  exact bounded_zero _ _ hb

#print axioms sub_self_zeroCells
#print axioms residual_zeroCells
#print axioms radius_zeroCells

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
