import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborResidueMatrix
import IPRADerivations.Core.Fubini

/-! Natural linear forms on the residue vector of one integral column.
The same exchange law is used over the local vector coordinates and
then over all the split places. -/

set_option autoImplicit false
set_option maxHeartbeats 330000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborLinear

open_ipra
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open SpreadNeighborScalar (residue subst_residue)
open SpreadNeighborResidueMatrix (linear subst_linear body_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def summand (W R : PTm 2) : PTm 2 :=
  inst2 W (var 0) (fstT (var 1)) *
    inst2 R (fstT (sndT (var 1))) (pairT (var 0) (sndT (sndT (var 1))))

def contract (W R : PTm 2) : PTm 2 :=
  ap2 (sumF (summand W R)) (fstT (var 1))
    (pairT (fstT (sndT (var 1))) (pairT (var 0) (sndT (sndT (var 1)))))

def kernel (W R : PTm 2) : PTm 3 :=
  let e := var 2
  let z := sndT (sndT e)
  inst2 W (var 0) (fstT e) * (inst2 R (var 1) (pairT (var 0) (fstT (sndT e))) *
    residue (cell (fstT (sndT z)) (var 1) (sndT (sndT z))) (fstT z))

theorem summand_at (W R : PTm 2) (a j u y : PTm n) :
    Γ ⊢[PRAAx] inst2 (summand W R) a (pairT u (pairT j y)) ≐
      inst2 W a u * inst2 R j (pairT a y) := by
  change Γ ⊢[PRAAx] Syn.subst ![a,pairT u (pairT j y)] (summand W R) ≐ _
  simp only [summand,subst_inst2,subst_pairT,subst_fstT,subst_sndT,PTm.subst_mul,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw* [fst_pair,snd_pair]

theorem contract_at (W R : PTm 2) (j J u y : PTm n) :
    Γ ⊢[PRAAx] inst2 (contract W R) j (pairT J (pairT u y)) ≐
      ap2 (sumF (summand W R)) J (pairT u (pairT j y)) := by
  ipra_eval [contract]

theorem kernel_at (W R : PTm 2) (a j u y D X k : PTm n) :
    Γ ⊢[PRAAx] inst3 (kernel W R) a j (pairT u (pairT y (pairT D (pairT X k)))) ≐
      inst2 W a u * (inst2 R j (pairT a y) * residue (cell X j k) D) := by
  change Γ ⊢[PRAAx] Syn.subst ![a,j,pairT u (pairT y (pairT D (pairT X k)))] (kernel W R) ≐ _
  simp only [kernel,subst_inst2,subst_pairT,subst_fstT,subst_sndT,PTm.subst_mul,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons,subst_residue,subst_cell]
  ipra_rw* [fst_pair,snd_pair] using [subst_residue,subst_cell]

theorem by_row (W R : PTm 2) (N D X k u y a : PTm n) :
    Γ ⊢[PRAAx] inst2 (oB (kernel W R)) a (pairT N (pairT u (pairT y (pairT D (pairT X k))))) ≐
      inst2 W a u * linear R N D (pairT a y) X k := by
  refine (oB_at _ _ _ _).eqTrans ?_
  apply sum_scale_bounded
  ipra_enter [hj]
  rw [inst2_rowB]
  ipra_rw [fst_pair,snd_pair]
  exact (kernel_at _ _ _ _ _ _ _ _ _).eqTrans (congrMul (.eqRefl _) (body_at _ _ _ _ _ _).eqSymm)

theorem by_column (W R : PTm 2) (D X k J u y j : PTm n) :
    Γ ⊢[PRAAx] inst2 (pB (kernel W R)) j (pairT J (pairT u (pairT y (pairT D (pairT X k))))) ≐
      inst2 (SpreadNeighborResidueMatrix.body (contract W R)) j
        (pairT (pairT J (pairT u y)) (pairT D (pairT X k))) := by
  refine (pB_at _ _ _ _).eqTrans (.eqTrans ?_ (body_at _ _ _ _ _ _).eqSymm)
  ipra_rw [contract_at,mul_comm]
  apply sum_scale_bounded
  ipra_enter [ha] using [subst_residue,subst_cell]
  rw [inst2_colB]
  ipra_rw [fst_pair,snd_pair]
  refine (kernel_at _ _ _ _ _ _ _ _ _).eqTrans (.eqTrans ?_
    (congrMul (.eqRefl _) (summand_at _ _ _ _ _ _).eqSymm))
  ipra_ring

theorem exchange (T W R : PTm 2) (N D X k J z u y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift J) ⟶
      inst2 T (var 0) (Syn.shift z) ≐ inst2 W (var 0) (Syn.shift u) *
        linear R (Syn.shift N) (Syn.shift D) (pairT (var 0) (Syn.shift y)) (Syn.shift X) (Syn.shift k))) :
    Γ ⊢[PRAAx] ap2 (sumF T) J z ≐ linear (contract W R) N D (pairT J (pairT u y)) X k := by
  refine .eqTrans ?_ ((fubini (kernel W R) J N (pairT u (pairT y (pairT D (pairT X k))))).eqTrans ?_)
  · apply sum_congr_bounded
    ipra_enter [ha]
    exact (h.allOpen.wk.impE ha).eqTrans (by_row _ _ _ _ _ _ _ _ _).eqSymm
  · apply sum_congr_bounded
    ipra_enter [hj]
    exact by_column _ _ _ _ _ _ _ _ _

#print axioms exchange

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborLinear
