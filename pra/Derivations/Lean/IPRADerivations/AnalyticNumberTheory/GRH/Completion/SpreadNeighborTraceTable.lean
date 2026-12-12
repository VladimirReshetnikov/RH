import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborIntegralBasis

/-! The trace matrix of the integral basis. Compute both summands
of the split pairing, exchange the two vector indices, then sum
over the places. The resulting row evaluates on any column through
its ordinary natural residue vector. -/

set_option autoImplicit false
set_option maxHeartbeats 360000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceTable

open_ipra
open SpreadNeighborMatrix (transpose transpose_at)
open SpreadNeighborIntegralBasis (Basis shape subst_shape coordinate coordinate_at pairRow pair_at
  traceRow data subst_data)
open SpreadNeighborLinear (contract contract_at summand summand_at exchange)
open SpreadNeighborIntegral (column subst_column)
open SpreadNeighborResidueMatrix (linear subst_linear body_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def address (i l j y : PTm n) :=
  pairT (succ i) (pairT (pairT j (pairT l y)) (pairT l y))

ipra_subst address

theorem flip (B : Basis) (U V : PTm 2) (i l j y R t N D : PTm n)
    (h : Γ ⊢[PRAAx] shape B N D y) :
    Γ ⊢[PRAAx] inst2 (contract (coordinate B U) V) j
      (pairT (succ i) (pairT (pairT l (column R y t)) (pairT l y))) ≐
      linear (contract (transpose V) U) N D (address i l j y) R t := by
  refine (contract_at _ _ _ _ _ _).eqTrans ?_
  refine exchange (summand (coordinate B U) V) (transpose V) U _ _ _ _ _ _
    (pairT j (pairT l y)) (pairT l y) ?_
  ipra_enter [ha] with [h] using [subst_shape,subst_column,subst_linear]
  ipra_rw [summand_at,transpose_at,coordinate_at _ _ _ _ _ _ _ _ _ h,mul_comm]

def block (B : Basis) : PTm 2 :=
  let l := fstT (var 1)
  let z := sndT (var 1)
  let a := address (fstT z) l (fstT (sndT z)) (sndT (sndT z))
  inst2 (contract (transpose B.first) B.second) (var 0) a +
    inst2 (contract (transpose B.second) B.first) (var 0) a

theorem block_at (B : Basis) (i l j y a : PTm n) :
    let z := address i l j y
    Γ ⊢[PRAAx] inst2 (block B) a (pairT l (pairT i (pairT j y))) ≐
      inst2 (contract (transpose B.first) B.second) a z +
      inst2 (contract (transpose B.second) B.first) a z := by
  intro z
  change Γ ⊢[PRAAx] Syn.subst ![a,pairT l (pairT i (pairT j y))] (block B) ≐ _
  simp only [block,z,subst_inst2,subst_address,subst_fstT,subst_sndT,PTm.subst_add,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw* [fst_pair,snd_pair] using [subst_address]

theorem block_form (B : Basis) (i l j y R t N D : PTm n)
    (h : Γ ⊢[PRAAx] shape B N D y) :
    Γ ⊢[PRAAx] inst2 (pairRow B) j (pairT l (pairT i (pairT (column R y t) y))) ≐
      linear (block B) N D (pairT l (pairT i (pairT j y))) R t := by
  refine (pair_at _ _ _ _ _ _).eqTrans ((congrAdd
    (flip B B.second B.first _ _ _ _ _ _ _ _ h)
    (flip B B.first B.second _ _ _ _ _ _ _ _ h)).eqTrans ?_)
  unfold linear
  ipra_sum_lin on N [ha] using [subst_address]
  ipra_rw [body_at,body_at,body_at,block_at]
  ipra_ring

def gram (B : Basis) := contract one (block B)

theorem trace (B : Basis) (i f j y R t N D : PTm n)
    (h : Γ ⊢[PRAAx] shape B N D y) :
    Γ ⊢[PRAAx] inst2 (traceRow B) j (data i f (column R y t) y) ≐
      linear (gram B) N D (data i f j y) R t := by
  refine (contract_at _ _ _ _ _ _).eqTrans ?_
  refine exchange (summand one (pairRow B)) one (block B) _ _ _ _ _ _ zero (pairT i (pairT j y)) ?_
  ipra_enter [hl] with [h] using [subst_shape,subst_column,subst_linear]
  refine (summand_at _ _ _ _ _ _).eqTrans ?_
  exact congrMul (.eqRefl _) (block_form B _ _ _ _ _ _ _ _ h)

#print axioms trace

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceTable
