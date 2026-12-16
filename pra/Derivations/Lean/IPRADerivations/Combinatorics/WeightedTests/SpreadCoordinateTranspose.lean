import IPRADerivations.Combinatorics.WeightedTests.SpreadResidueMatrix

/-! # Transposition of packed rows

Read columns of the original table as rows of a new table. Exchanging
the two finite sums gives adjointness modulo q, with no primality or
canonical representative assumptions. -/

set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot

open_ipra
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed subst_packed packed_digit)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (rem_sum_congr rem_mul_congr rem_rem')

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {q d j : PTm n}

private def column (R : PTm 2) : PTm 2 :=
  let iz := sndT (var 1)
  digit (fstT (var 1)) (inst2 R (var 0) (sndT iz)) (fstT iz)

def transpose (R : PTm 2) : PTm 2 :=
  let q := fstT (var 1)
  let dz := sndT (var 1)
  packed (column R) (fstT dz) (pairT q (pairT (var 0) (sndT dz))) q

private theorem column_at (R : PTm 2) (q i j z : PTm n) :
    Γ ⊢[PRAAx] inst2 (column R) j (pairT q (pairT i z)) ≐ digit q (inst2 R j z) i := by
  change Γ ⊢[PRAAx] Syn.subst ![j,pairT q (pairT i z)] (column R) ≐ _
  simp only [column,subst_digit,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [subst_digit,subst_inst2]

theorem transpose_at (R : PTm 2) (i z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] digit q (inst2 (transpose R) i (pairT q (pairT d z))) j ≐
      digit q (inst2 R j z) i := by
  have e : Γ ⊢[PRAAx] inst2 (transpose R) i (pairT q (pairT d z)) ≐
      packed (column R) d (pairT q (pairT i z)) q := by
    ipra_eval [transpose,subst_packed]
  ipra_rw [e] using [subst_digit]
  refine (packed_digit _ _ _ _ _ ?_ hj).eqTrans (column_at _ _ _ _ _)
  ipra_enter [_hi] with [hq]
  exact lt_congr (column_at _ _ _ _ _).eqSymm (.eqRefl _)
    (div_mod_at (Common.pos_of_one_le hq)).andE₂

private def args (q x y z : PTm n) := pairT (pairT q x) (pairT y z)
ipra_subst args

private def cell (R : PTm 2) : PTm 3 :=
  let qx := fstT (var 2)
  let yz := sndT (var 2)
  let q := fstT qx
  digit q (sndT qx) (var 0) *
    (digit q (inst2 R (var 0) (sndT yz)) (var 1) * digit q (fstT yz) (var 1))

private theorem cell_at (R : PTm 2) (q x y z i j : PTm n) :
    Γ ⊢[PRAAx] inst3 (cell R) i j (args q x y z) ≐
      digit q x i * (digit q (inst2 R i z) j * digit q y j) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,j,args q x y z] (cell R) ≐ _
  simp only [cell,args,PTm.subst_mul,subst_digit,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons]
  ipra_pair_simp using [subst_digit,subst_inst2]

private theorem row_sum (R : PTm 2) (q d x y z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (oB (cell R)) i (pairT d (args q x y z)) ≐
      digit q x i * dot q d (inst2 R i z) y := by
  refine (oB_at _ _ _ _).eqTrans ?_
  unfold dot
  apply sum_scale_bounded
  ipra_enter [_hj] using [subst_args,subst_digit,subst_inst2]
  rw [inst2_rowB]
  refine (congrInst3 _ (fst_pair _ _) (.eqRefl _) (snd_pair _ _)).eqTrans ?_
  exact (cell_at R _ _ _ _ _ _).eqTrans (congrMul (.eqRefl _) (product_at _ _ _ _).eqSymm)

private theorem column_sum (R : PTm 2) (d x y z j : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] inst2 (pB (cell R)) j (pairT d (args q x y z)) ≐
      digit q y j * dot q d (inst2 (transpose R) j (pairT q (pairT d z))) x := by
  refine (pB_at _ _ _ _).eqTrans ?_
  unfold dot
  apply sum_scale_bounded
  ipra_enter [hi] with [hq] using [subst_args,subst_digit,subst_inst2]
  rw [inst2_colB]
  refine (congrInst3 _ (.eqRefl _) (fst_pair _ _) (snd_pair _ _)).eqTrans ?_
  refine (cell_at R _ _ _ _ _ _).eqTrans ?_
  ipra_rw [product_at,transpose_at R _ _ hq hi] using [subst_digit]
  ipra_ring

private theorem expand_row (R : PTm 2) (x y z : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] rem (inst2 productDigit j (pairT q (pairT x (matVec R q d y z)))) q ≐
      rem (digit q x j * dot q d (inst2 R j z) y) q := by
  ipra_rw [product_at,matVec_at R _ _ hq hj] using [subst_digit,subst_matVec]
  have pos := Common.pos_of_one_le hq
  exact rem_mul_congr pos (.eqRefl _) (rem_rem' _ pos)

theorem dot_transpose (R : PTm 2) (d x y z : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] rem (dot q d x (matVec R q d y z)) q ≐
      rem (dot q d y (matVec (transpose R) q d x (pairT q (pairT d z)))) q := by
  have exchange := congrAp2 remF (fubini (Γ := Γ) (cell R) d d (args q x y z)) (.eqRefl q)
  refine Prf.eqTrans ?_ (exchange.eqTrans (Prf.eqSymm ?_))
  · unfold dot
    refine rem_sum_congr _ _ _ _ _ (Common.pos_of_one_le hq) ?_
    ipra_enter [hi] with [hq] using [subst_args,subst_matVec]
    exact (expand_row R _ _ _ hq hi).eqTrans
      (congrAp2 remF (row_sum R _ _ _ _ _ _).eqSymm (.eqRefl _))
  · unfold dot
    refine rem_sum_congr _ _ _ _ _ (Common.pos_of_one_le hq) ?_
    ipra_enter [hj] with [hq] using [subst_args,subst_matVec]
    exact (expand_row (transpose R) _ _ _ hq hj).eqTrans
      (congrAp2 remF (column_sum R _ _ _ _ _ hq).eqSymm (.eqRefl _))

#print axioms transpose_at
#print axioms dot_transpose

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot
