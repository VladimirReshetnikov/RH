import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPulledMetric

/-! # A triangle of pulled-back forms for commuting operators

Use the starting coordinates at every node, so each lift is represented
by the identity and the operator S_i acts on descent. Commutativity
gives the second square law with the prescribed multiplier C(i,k).
The identities are algebraic. They do not certify positive definiteness
of the resulting forms or identify them with an external metric. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalPulledMetric

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_up_shift')
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalCommutingTriangle (commute_transpose)
open RationalCyclicAction (commutes subst_commutes)
open RationalDivision (rationalEq_refl)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open RationalLiftChainExchange (LiftTriangle LiftTriangleValid BaseIsometry FirstAdjoint
  StemIdentity SquareCommutes AdjointIntertwines SquareAdjoint metricGram_id_basis)
open RationalLiftChainExchange renaming inst1 → readAt, subst_inst1 → subst_readAt
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_mul_left scaleMat_mul_right
  scaleMat_scaleMat scaleMat_congr_matEq scaleMat_one)
open RationalLocalOptimalCarry (transpose_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (transpose_scaleMat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {S : PTm 2} {d : PTm 1} {m x i j : PTm n}

def commuting (S : PTm 2) (d : PTm 1) (m x : PTm n) :=
  let y := Syn.shift (Syn.shift x)
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    Fm.all (lt (var 0) (Syn.shift (Syn.shift m)) ⟶
      commutes (inst2 S (var 1) y) (inst2 S (var 0) y) (readAt d y)))

ipra_subst commuting [Syn.shift_subst,Syn.subst_shift,subst_readAt,subst_inst2,subst_commutes]

theorem commuting_at (h : Γ ⊢[PRAAx] commuting S d m x)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] commutes (inst2 S i x) (inst2 S j x) (readAt d x) := by
  have r := h.allE i
  simp only [Fm.subst_imp,Fm.subst_all,subst_lt,subst_commutes,subst_inst2,subst_readAt,
    Syn.subst_var,Syn.subst_inst_shift,subst_up_shift',Syn.inst_zero,
    Syn.up_zero,Syn.up_succ,show (1 : Fin (n+2)) = Fin.succ 0 from rfl] at r
  ipra_elim (r.impE hi) at j with [hj] using [subst_commutes,subst_inst2,subst_readAt]

def triangle (S : PTm 2) (C : PTm 3) (d H : PTm 1) : LiftTriangle where
  dim := readAt d (var 2)
  G := node S C d H (var 0) (var 1) (var 2)
  L := identityMat (readAt d (var 2))
  D := inst2 S (var 0) (var 2)
  Ladj := arrow S C d (var 0) (var 1) (var 2)
  J := identityMat (readAt d (var 1))
  S := S
  d₀ := d
  G₀ := H
  lam := scalarOne
  alpha := scalarOne
  mu := scalarOne
  kappa := C

theorem node_one (S : PTm 2) (C : PTm 3) (d H : PTm 1) (i x : PTm n) :
    let b := readAt d x
    Γ ⊢[PRAAx] matEq (node S C d H i one x)
      (matMul (transpose (inst2 S i x) b b) (readAt H x) b b b) b b := by
  intro b
  refine matEq_trans (matEq_of_eq (node_succ S C d H i zero x)) ?_
  dsimp only [next,arrow]
  ipra_rw [node_zero,increment_zero,add_zero] using [subst_matEq,subst_matMul,subst_transpose,
    subst_scaleMat,subst_inst2]
  exact matMul_congr_left _ _ _ _ (transpose_congr_matEq (scaleMat_one _ _ _))

private theorem scaled_step {A B b a c e : PTm n} (h : Γ ⊢[PRAAx] commutes A B b)
    (w : Γ ⊢[PRAAx] rationalEq a (multiply c e)) :
    Γ ⊢[PRAAx] matEq (matMul (transpose (scaleMat a B b b) b b) (transpose A b b) b b b)
      (scaleMat c (matMul (transpose A b b) (transpose (scaleMat e B b b) b b) b b b) b b) b b := by
  refine matEq_trans (matMul_congr_left _ b b b (transpose_scaleMat _ _ _ _))
    (matEq_trans (scaleMat_mul_right _ _ _ _ _ _) ?_)
  refine matEq_trans (scaleMat_congr_matEq w (commute_transpose h)) (matEq_symm ?_)
  refine matEq_trans (scaleMat_congr_matEq (rationalEq_refl c)
    (matMul_congr_right _ b b b (transpose_scaleMat _ _ _ _))) ?_
  exact matEq_trans (scaleMat_congr_matEq (rationalEq_refl c) (scaleMat_mul_left _ _ _ _ _ _))
    (scaleMat_scaleMat _ _ _ _ _)

private theorem square (C : PTm 3) (H : PTm 1) {k : PTm n}
    (h : Γ ⊢[PRAAx] commutes (inst2 S i x) (inst2 S (succ (i+k)) x) (readAt d x)) :
    let b := readAt d x
    let B := transpose (arrow S C d i (succ k) x) b b
    let A := transpose (inst2 S i x) b b
    let G := node S C d H (succ i) k x
    let G' := node S C d H (succ i) (succ k) x
    Γ ⊢[PRAAx] matEq (scaleMat scalarOne (matMul (matMul B A b b b) G b b b) b b)
      (scaleMat (inst3 C i k x) (matMul A (matMul G' (identityMat b) b b b) b b b) b b) b b := by
  intro b B A G G'
  have t : Γ ⊢[PRAAx] matEq (matMul B A b b b)
      (scaleMat (inst3 C i k x) (matMul A (transpose (arrow S C d (succ i) k x) b b) b b b) b b)
      b b := by
    unfold B arrow
    ipra_rw [add_succ,succ_add] using [subst_matEq,subst_scaleMat,subst_matMul,subst_inst2,subst_transpose]
    exact scaled_step h (increment_succ C i k x)
  refine matEq_trans (scaleMat_one _ _ _) (matEq_trans (matMul_congr_left G b b b t)
    (matEq_trans (scaleMat_mul_right _ _ _ _ _ _) ?_))
  refine scaleMat_congr_matEq (rationalEq_refl _) (matEq_trans (matMul_assoc _ _ _ _ _ _ _) ?_)
  exact matMul_congr_right A b b b (matEq_symm (matEq_trans (matMul_id_right G' b b)
    (matEq_of_eq (node_succ S C d H (succ i) k x))))

theorem embedding_at (S : PTm 2) (C : PTm 3) (d H : PTm 1) (i x : PTm n) :
    (triangle S C d H).JAt i x = identityMat (readAt d x) := by
  simp only [LiftTriangle.JAt,triangle,inst2,subst_identityMat,subst_readAt,Syn.subst_var,
    Matrix.cons_val_one,Matrix.cons_val_zero]

theorem valid (C : PTm 3) (H : PTm 1) (s : Γ ⊢[PRAAx] commuting S d m x) :
    Γ ⊢[PRAAx] LiftTriangleValid (triangle S C d H) m x := by
  simp only [LiftTriangleValid,BaseIsometry,FirstAdjoint,StemIdentity,SquareCommutes,
    AdjointIntertwines,SquareAdjoint,embedding_at]
  simp only [LiftTriangle.dimAt,LiftTriangle.GAt,LiftTriangle.LAt,LiftTriangle.LadjAt,
    LiftTriangle.DAt,LiftTriangle.SAt,LiftTriangle.d₀At,LiftTriangle.G₀At,LiftTriangle.lamAt,
    LiftTriangle.alphaAt,LiftTriangle.muAt,triangle,inst3,subst_readAt,subst_inst2,subst_scalarOne,
    subst_node,subst_arrow,subst_identityMat,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  refine .andI ?_ (.andI ?_ (.andI ?_ (.andI ?_ (.andI ?_ ?_))))
  · ipra_enter [_hi]
    exact matEq_trans (metricGram_id_basis _ _) (matEq_of_eq (node_zero _ _ _ _ _ _))
  · ipra_enter [_hi]
    refine matEq_trans (matMul_congr_right _ _ _ _ (matMul_id_right _ _ _))
      (matEq_trans (matMul_id_right _ _ _) ?_)
    refine matEq_trans (node_one _ _ _ _ _ _) (matEq_symm ?_)
    exact matEq_trans (matMul_id_right _ _ _)
      (matMul_congr_right _ _ _ _ (matEq_of_eq (node_zero _ _ _ _ _ _)))
  · ipra_enter [_hi]
    exact matEq_trans (matMul_id_right _ _ _)
      (matEq_trans (matMul_id_right _ _ _) (matEq_symm (matMul_id_left _ _ _)))
  · ipra_enter [_hi,_hk,_hj]
    exact scaleMat_congr_matEq (rationalEq_refl _)
      (matEq_trans (matMul_id_left _ _ _) (matEq_symm (matMul_id_right _ _ _)))
  · ipra_enter [_hi,_hk,_hj]
    exact matEq_trans (matMul_id_right _ _ _) (matEq_of_eq (node_succ _ _ _ _ _ _ _))
  · ipra_enter [hi,_hk,hj] with [s] using [subst_commuting]
    exact square C H (commuting_at s hi hj)

#print axioms valid
#print axioms commuting_at
#print axioms node_one

end LeanProofs.IPRA.Analysis.RationalPulledMetric
