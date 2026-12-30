import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalScheduledRows

/-! # Evaluating the tables of a common list

A single matrix equality per term gives the simultaneous
factorization for all coordinates. A second equality per term
makes the right factor of each coordinate independent of the
position in the list. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalRowProducts

open_ipra

open RationalLevelPrefix (nextRow subst_nextRow)
open RationalLocalDefect (matEq_subMat)
open RationalMatrixAlgebra
open RationalMatrixValuation (nextRow_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E F Q S : PTm 2}
  {N M i j s m y Y k d L r z A B : PTm n}

theorem same_row (hi : Γ ⊢[PRAAx] lt i s) (e : Γ ⊢[PRAAx] matEq A B s k) :
    Γ ⊢[PRAAx] matEq (nextRow A i k) (nextRow B i k) one k :=
  matEq_subMat (le_congr (succ_eq_add_one i) (.eqRefl s) hi)
    (le_congr (zero_add k).eqSymm (.eqRefl _) (le_refl k)) e

def termProducts (E F : PTm 2) (N s m y Y k d L : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    matEq (matMul (inst2 E (var 0) (Syn.shift y)) (Syn.shift Y)
      (Syn.shift s) (Syn.shift m) (Syn.shift k))
      (matMul (inst2 F (var 0) (Syn.shift y)) (Syn.shift L)
        (Syn.shift s) (Syn.shift d) (Syn.shift k)) (Syn.shift s) (Syn.shift k))

ipra_subst termProducts [Syn.subst_shift,Syn.shift_subst,subst_matEq,subst_matMul,subst_inst2]

theorem product_at (a : Γ ⊢[PRAAx] termProducts E F N s m y Y k d L)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] matEq (matMul (inst2 E j y) Y s m k) (matMul (inst2 F j y) L s d k) s k := by
  ipra_elim a at j with [hj] using [termProducts,subst_matEq,subst_matMul,subst_inst2]

theorem scheduled_factors (hm : Γ ⊢[PRAAx] le m M) (hd : Γ ⊢[PRAAx] le d M)
    (a : Γ ⊢[PRAAx] termProducts E F N s m y Y k d L) :
    Γ ⊢[PRAAx] factors count (slices E) (slices F) s m (schedule N M y) Y k d L := by
  unfold factors
  ipra_enter [hi] with [hm,hd,a] using
    [subst_matEq,subst_matMul,subst_inst2,subst_schedule,subst_termProducts]
  ipra_scope i sh Δ shifting [N,M,y]
  ipra_rw [count_at i N' M' y'] using [subst_matEq,subst_matMul]
  apply matEq_of_sameRows
  unfold sameRows
  ipra_enter [hj] with [hi,hm,hd,a] using
    [subst_nextRow,subst_matEq,subst_matMul,subst_inst2,subst_schedule,subst_termProducts]
  exact ipra_chain matEq_trans with matEq_symm [← nextRow_mul _ _ _ _ hj,
    matMul_congr_left _ _ _ _ (slice_row E _ _ hj hm), nextRow_mul _ _ _ _ hi,
    same_row hi (product_at a hj), ← nextRow_mul _ _ _ _ hi,
    ← matMul_congr_left _ _ _ _ (slice_row F _ _ hj hd), nextRow_mul _ _ _ _ hj]

def termActions (Q S F : PTm 2) (N s r d y z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    matEq (inst2 F (var 0) (Syn.shift y))
      (actRows S (inst2 Q (var 0) (Syn.shift y)) (Syn.shift s)
        (Syn.shift r) (Syn.shift d) (Syn.shift z)) (Syn.shift s) (Syn.shift d))

ipra_subst termActions [Syn.subst_shift,Syn.shift_subst,subst_matEq,subst_actRows,subst_inst2]

theorem action_at (a : Γ ⊢[PRAAx] termActions Q S F N s r d y z)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] matEq (inst2 F j y) (actRows S (inst2 Q j y) s r d z) s d := by
  ipra_elim a at j with [hj] using [termActions,subst_matEq,subst_actRows,subst_inst2]

theorem scheduled_split (hr : Γ ⊢[PRAAx] le r M) (hd : Γ ⊢[PRAAx] le d M)
    (a : Γ ⊢[PRAAx] termActions Q S F N s r d y z) :
    Γ ⊢[PRAAx] splitTables count (slices Q) S (slices F) s r d (schedule N M y) z := by
  unfold splitTables
  ipra_enter [hi] with [hr,hd,a] using
    [subst_matEq,subst_matMul,subst_inst2,subst_schedule,subst_termActions]
  ipra_scope i sh Δ shifting [N,M,y]
  ipra_rw [count_at i N' M' y'] using [subst_matEq,subst_matMul]
  apply matEq_of_sameRows
  unfold sameRows
  ipra_enter [hj] with [hi,hr,hd,a] using
    [subst_nextRow,subst_matEq,subst_matMul,subst_inst2,subst_schedule,subst_termActions]
  exact ipra_chain matEq_trans with matEq_symm [slice_row F _ _ hj hd,
    same_row hi (action_at a hj),actRows_row S _ _ _ _ hi,
    ← matMul_congr_left _ _ _ _ (slice_row Q _ _ hj hr),nextRow_mul _ _ _ _ hj]

#print axioms same_row
#print axioms product_at
#print axioms scheduled_factors
#print axioms action_at
#print axioms scheduled_split

end LeanProofs.IPRA.Analysis.RationalRowProducts
