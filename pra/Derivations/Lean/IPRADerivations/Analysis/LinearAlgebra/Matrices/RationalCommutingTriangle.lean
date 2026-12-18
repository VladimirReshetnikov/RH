import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicCommutation

/-! # A lift triangle from operators on one metric space

The arrow from (i,k) to (i,k+1) applies L_{i+k}. Descent from
(i,k+1) to (i+1,k) applies the adjoint R_i. The two square identities
follow when R_i commutes with each later operator and its adjoint.
All edge weights are one. No positivity or invertibility is required.
This construction uses one space at every node. In particular, realizing
a given family of varying spaces by these operators is a separate problem. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalCommutingTriangle

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_up_shift')
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalCyclicAction (commutes subst_commutes)
open RationalDivision (rationalEq_refl)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open RationalLiftChainExchange (LiftTriangle LiftTriangleValid BaseIsometry FirstAdjoint
  StemIdentity SquareCommutes AdjointIntertwines SquareAdjoint metricGram_id_basis)
open RationalLiftChainExchange renaming inst1 → readAt, subst_inst1 → subst_readAt
open RationalLocalInversion (subst_scaleMat scaleMat_congr_matEq)
open RationalLocalOptimalCarry (transpose_congr_matEq transpose_matMul transpose_transpose)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {L R : PTm 2} {d G : PTm 1} {m x i j : PTm n}

def stem (L R : PTm 2) (d : PTm 1) :=
  let b := readAt d (var 1 : PTm 2)
  matMul R L b b b

def triangle (L R : PTm 2) (d G : PTm 1) : LiftTriangle where
  dim := readAt d (var 2)
  G := readAt G (var 2)
  L := inst2 L (var 0 + var 1) (var 2)
  D := inst2 R (var 0) (var 2)
  Ladj := inst2 R (var 0 + var 1) (var 2)
  J := identityMat (readAt d (var 1))
  S := stem L R d
  d₀ := d
  G₀ := G
  lam := scalarOne
  alpha := scalarOne
  mu := scalarOne
  kappa := scalarOne

def adjoint (A B H b : PTm n) :=
  matEq (matMul H A b b b) (matMul (transpose B b b) H b b b) b b

def adjoints (L R : PTm 2) (d G : PTm 1) (m x : PTm n) :=
  let y := Syn.shift x
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    adjoint (inst2 L (var 0) y) (inst2 R (var 0) y) (readAt G y) (readAt d y))

def swaps (L R : PTm 2) (d : PTm 1) (m x : PTm n) :=
  let y := Syn.shift (Syn.shift x)
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    Fm.all (lt (var 1) (var 0) ⟶ lt (var 0) (Syn.shift (Syn.shift m)) ⟶
      commutes (inst2 L (var 0) y) (inst2 R (var 1) y) (readAt d y) ⋏
      commutes (inst2 R (var 1) y) (inst2 R (var 0) y) (readAt d y)))

ipra_subst adjoint
ipra_subst adjoints [Syn.shift_subst,Syn.subst_shift,subst_readAt,subst_inst2,subst_adjoint]
ipra_subst swaps [Syn.shift_subst,Syn.subst_shift,subst_readAt,subst_inst2,subst_commutes]

theorem stem_at (L R : PTm 2) (d : PTm 1) (i x : PTm n) :
    inst2 (stem L R d) i x =
      matMul (inst2 R i x) (inst2 L i x) (readAt d x) (readAt d x) (readAt d x) := by
  simp only [stem,inst2,subst_matMul,subst_readAt,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]

theorem adjoint_at (h : Γ ⊢[PRAAx] adjoints L R d G m x) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] adjoint (inst2 L i x) (inst2 R i x) (readAt G x) (readAt d x) := by
  ipra_elim h at i with [hi] using [adjoints,subst_adjoint,subst_inst2,subst_readAt]

theorem swaps_at (h : Γ ⊢[PRAAx] swaps L R d m x) (hi : Γ ⊢[PRAAx] lt i m)
    (hij : Γ ⊢[PRAAx] lt i j) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] commutes (inst2 L j x) (inst2 R i x) (readAt d x) ⋏
      commutes (inst2 R i x) (inst2 R j x) (readAt d x) := by
  have r := h.allE i
  simp only [Fm.subst_imp,Fm.subst_all,subst_lt,subst_commutes,subst_inst2,subst_readAt,
    Fm.subst_and,Syn.subst_var,Syn.subst_inst_shift,subst_up_shift',Syn.inst_zero,
    Syn.up_zero,Syn.up_succ,show (1 : Fin (n+2)) = Fin.succ 0 from rfl] at r
  ipra_elim (r.impE hi) at j with [hij,hj] using [subst_commutes,subst_inst2,subst_readAt]

theorem commute_transpose {A B b : PTm n} (h : Γ ⊢[PRAAx] commutes A B b) :
    Γ ⊢[PRAAx] commutes (transpose B b b) (transpose A b b) b :=
  matEq_trans (matEq_symm (transpose_matMul A B b b b))
    (matEq_trans (transpose_congr_matEq h) (transpose_matMul B A b b b))

private theorem second_square {A B C H b : PTm n}
    (a : Γ ⊢[PRAAx] adjoint A B H b) (s : Γ ⊢[PRAAx] commutes C B b) :
    Γ ⊢[PRAAx] matEq
      (matMul (matMul (transpose B b b) (transpose C b b) b b b) H b b b)
      (matMul (transpose C b b) (matMul H A b b b) b b b) b b :=
  matEq_trans (matMul_congr_left H b b b (commute_transpose s))
    (matEq_trans (matMul_assoc _ _ _ _ _ _ _) (matMul_congr_right _ b b b (matEq_symm a)))

theorem embedding_at (L R : PTm 2) (d G : PTm 1) (i x : PTm n) :
    (triangle L R d G).JAt i x = identityMat (readAt d x) := by
  simp only [LiftTriangle.JAt,triangle,inst2,subst_identityMat,subst_readAt,Syn.subst_var,
    Matrix.cons_val_one,Matrix.cons_val_zero]

theorem valid (a : Γ ⊢[PRAAx] adjoints L R d G m x)
    (s : Γ ⊢[PRAAx] swaps L R d m x) :
    Γ ⊢[PRAAx] LiftTriangleValid (triangle L R d G) m x := by
  simp only [LiftTriangleValid,BaseIsometry,FirstAdjoint,StemIdentity,SquareCommutes,
    AdjointIntertwines,SquareAdjoint,embedding_at]
  simp only [LiftTriangle.dimAt,LiftTriangle.GAt,
    LiftTriangle.LAt,LiftTriangle.LadjAt,LiftTriangle.DAt,LiftTriangle.SAt,LiftTriangle.d₀At,
    LiftTriangle.G₀At,LiftTriangle.lamAt,LiftTriangle.alphaAt,LiftTriangle.muAt,LiftTriangle.kappaAt,
    triangle,inst3,stem_at,subst_readAt,subst_inst2,subst_scalarOne,PTm.subst_add,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  refine .andI ?_ (.andI ?_ (.andI ?_ (.andI ?_ (.andI ?_ ?_))))
  · ipra_enter [_hi]
    exact metricGram_id_basis _ _
  · ipra_enter [hi] with [a] using [subst_adjoints]
    ipra_rw [add_zero] using [subst_matEq,subst_matMul,subst_inst2]
    exact matEq_trans (matMul_congr_right _ _ _ _ (matMul_id_right _ _ _))
      (matEq_trans (adjoint_at a hi) (matEq_symm (matMul_id_right _ _ _)))
  · ipra_enter [_hi]
    ipra_rw [add_zero] using [subst_matEq,subst_matMul,subst_inst2]
    exact matEq_trans (matMul_id_right _ _ _) (matEq_symm (matMul_id_left _ _ _))
  · ipra_enter [hi,_hk,hj] with [s] using [subst_swaps]
    ipra_rw [succ_add,add_succ] using [subst_matEq,subst_scaleMat,subst_matMul,subst_inst2]
    exact scaleMat_congr_matEq (rationalEq_refl _)
      (swaps_at s hi (Order.lt_succ_of_le (le_add_right _ _)) hj).andE₁
  · ipra_enter [_hi,_hk,hj] with [a] using [subst_adjoints]
    ipra_rw [add_succ] using [subst_matEq,subst_matMul,subst_inst2,subst_transpose]
    exact adjoint_at a hj
  · ipra_enter [hi,_hk,hj] with [s,a] using [subst_swaps,subst_adjoints]
    ipra_rw [succ_add,add_succ] using [subst_matEq,subst_scaleMat,subst_matMul,subst_inst2,
      subst_transpose]
    exact scaleMat_congr_matEq (rationalEq_refl _) (second_square (adjoint_at a hj)
      (swaps_at s hi (Order.lt_succ_of_le (le_add_right _ _)) hj).andE₂)

def transposed (L : PTm 2) (d : PTm 1) :=
  let b := readAt d (var 1 : PTm 2)
  transpose L b b

def euclidean (L : PTm 2) (d : PTm 1) :=
  triangle L (transposed L d) d (identityMat d)

theorem transposed_at (L : PTm 2) (d : PTm 1) (i x : PTm n) :
    inst2 (transposed L d) i x = transpose (inst2 L i x) (readAt d x) (readAt d x) := by
  simp only [transposed,inst2,subst_transpose,subst_readAt,Syn.subst_var,
    Matrix.cons_val_one,Matrix.cons_val_zero]

theorem identity_at (d : PTm 1) (x : PTm n) :
    readAt (identityMat d) x = identityMat (readAt d x) := subst_identityMat _ _

theorem valid_euclidean (s : Γ ⊢[PRAAx] swaps L (transposed L d) d m x) :
    Γ ⊢[PRAAx] LiftTriangleValid (euclidean L d) m x := by
  refine valid ?_ s
  unfold adjoints
  ipra_enter [_hi]
  rw [identity_at,transposed_at]
  exact matEq_trans (matMul_id_left _ _ _)
    (matEq_symm (matEq_trans (matMul_id_right _ _ _) (transpose_transpose _ _ _)))

#print axioms valid_euclidean
#print axioms valid
#print axioms swaps_at
#print axioms adjoint_at
#print axioms commute_transpose

end LeanProofs.IPRA.Analysis.RationalCommutingTriangle
