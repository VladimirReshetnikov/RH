import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCommutingTriangle

/-! # Pulling a family of bilinear forms back to the initial coordinates

Start every row with the same form H. Moving one step in row i
multiplies the form on the left by the transpose of S_{i+k}, scaled by
the product of C along the preceding antidiagonal. Thus the step
at k = 0 is unscaled, and moving an edge past the edge below it
introduces exactly the prescribed factor C(i,k). -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalPulledMetric

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (rationalEq_of_eq rationalEq_trans rationalEq_multiply_congr)
open RationalGaussianEmbedding (scalarOne)
open RationalLiftChainExchange (ratProd subst_ratProd ratProd_zero ratProd_shift ratProd_congr_bounded)
open RationalLiftChainExchange renaming inst1 → readAt, subst_inst1 → subst_readAt
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def diagonal (C : PTm 3) : PTm 2 :=
  inst3 C (fstT (var 1)+var 0) (monus (fstT (sndT (var 1))) (succ (var 0)))
    (sndT (sndT (var 1)))

def increment (C : PTm 3) (i k x : PTm n) :=
  ratProd (diagonal C) k (pairT i (pairT k x))

ipra_subst increment [subst_ratProd,subst_pairT]

theorem diagonal_at (C : PTm 3) (i k x t : PTm n) :
    Γ ⊢[PRAAx] inst2 (diagonal C) t (pairT i (pairT k x)) ≐
      inst3 C (i+t) (monus k (succ t)) x := by
  unfold diagonal
  rw [inst2,subst_inst3]
  simp only [subst_fstT,subst_sndT,PTm.subst_add,PTm.subst_succ,PTm.subst_monus,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [subst_inst3]

theorem increment_zero (C : PTm 3) (i x : PTm n) :
    Γ ⊢[PRAAx] increment C i zero x ≐ scalarOne := ratProd_zero _ _

theorem increment_succ (C : PTm 3) (i k x : PTm n) :
    Γ ⊢[PRAAx] rationalEq (increment C i (succ k) x)
      (multiply (inst3 C i k x) (increment C (succ i) k x)) := by
  refine rationalEq_trans (ratProd_shift _ _ _) (rationalEq_multiply_congr ?_
    (ratProd_congr_bounded _ _ _ _ _ ?_))
  · apply rationalEq_of_eq
    ipra_rw [diagonal_at,add_zero,succ_monus_succ,monus_zero] using [subst_inst3]
  · ipra_enter [_ht] using [subst_pairT]
    rw [inst2_shiftBody]
    apply rationalEq_of_eq
    ipra_rw [diagonal_at,diagonal_at,add_succ,succ_add,succ_monus_succ] using [subst_inst3]

def arrow (S : PTm 2) (C : PTm 3) (d : PTm 1) (i k x : PTm n) :=
  scaleMat (increment C i k x) (inst2 S (i+k) x) (readAt d x) (readAt d x)

ipra_subst arrow [subst_scaleMat,subst_increment,subst_inst2,subst_readAt]

def next (S : PTm 2) (C : PTm 3) (d : PTm 1) (i k x G : PTm n) :=
  let b := readAt d x
  matMul (transpose (arrow S C d i k x) b b) G b b b

ipra_subst next [subst_matMul,subst_transpose,subst_arrow,subst_readAt]

def initial (H : PTm 1) := readAt H (sndT (var 0 : PTm 1))
def step (S : PTm 2) (C : PTm 3) (d : PTm 1) : PTm 3 :=
  next S C d (fstT (var 2)) (var 0) (sndT (var 2)) (var 1)

def node (S : PTm 2) (C : PTm 3) (d H : PTm 1) (i k x : PTm n) :=
  ap2 (rec2 (initial H) (step S C d)) k (pairT i x)

ipra_subst node [subst_pairT]

theorem node_zero (S : PTm 2) (C : PTm 3) (d H : PTm 1) (i x : PTm n) :
    Γ ⊢[PRAAx] node S C d H i zero x ≐ readAt H x := by
  refine (rec2_zero (initial H) (step S C d) (pairT i x)).eqTrans ?_
  simp only [initial,subst_readAt,subst_sndT,Syn.subst_var,Matrix.cons_val_zero]
  ipra_rw [snd_pair] using [subst_readAt]

theorem node_succ (S : PTm 2) (C : PTm 3) (d H : PTm 1) (i k x : PTm n) :
    Γ ⊢[PRAAx] node S C d H i (succ k) x ≐ next S C d i k x (node S C d H i k x) := by
  have h := rec2_succ (Γ := Γ) (initial H) (step S C d) k (pairT i x)
  unfold step at h
  rw [subst_next] at h
  simp only [subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] at h
  refine h.eqTrans ?_
  ipra_rw [fst_pair,snd_pair] using [subst_next]

#print axioms increment_succ
#print axioms node_zero
#print axioms node_succ

end LeanProofs.IPRA.Analysis.RationalPulledMetric
