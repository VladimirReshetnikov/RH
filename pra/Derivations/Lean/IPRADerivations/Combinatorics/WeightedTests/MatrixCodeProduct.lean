import IPRADerivations.Combinatorics.WeightedTests.MatrixCodeAction

/-! # Multiply two square matrix codes without increasing their storage

The rows of AB are Bᵀ applied to each row of A. Pairing with a vector
then computes A(Bv) by the transpose identity. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded

open_ipra
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed subst_packed packed_lt packed_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {q d a b v i j : PTm n}

private def args (q d a b : PTm n) := pairT (pairT q d) (pairT a b)
ipra_subst args

private def productRow : PTm 2 :=
  let q := fstT (fstT (var 1))
  let d := sndT (fstT (var 1))
  let a := fstT (sndT (var 1))
  let b := sndT (sndT (var 1))
  matVec (transpose rows) q d (digit (pw q d) a (var 0))
    (pairT q (pairT d (pairT (pw q d) b)))

def mul (q d a b : PTm n) := packed productRow d (args q d a b) (pw q d)
ipra_subst mul [subst_packed,subst_args,pw]

private theorem productRow_at (q d a b i : PTm n) :
    Γ ⊢[PRAAx] inst2 productRow i (args q d a b) ≐
      matVec (transpose rows) q d (digit (pw q d) a i) (pairT q (pairT d (pairT (pw q d) b))) := by
  ipra_eval [productRow,args,subst_matVec,subst_digit,pw]

private theorem productRow_lt (d a b : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift d) ⟶
      lt (inst2 productRow (var 0) (Syn.shift (args q d a b))) (Syn.shift (pw q d))) := by
  ipra_enter [_hi] with [hq] using [subst_args,pw]
  exact lt_congr (productRow_at _ _ _ _ _).eqSymm (.eqRefl _) (matVec_lt _ _ _ _ hq)

theorem mul_lt (d a b : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] lt (mul q d a b) (size q d) := packed_lt _ _ _ _ (productRow_lt d a b hq)

theorem mul_row (a b : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] digit (pw q d) (mul q d a b) i ≐
      matVec (transpose rows) q d (digit (pw q d) a i) (pairT q (pairT d (pairT (pw q d) b))) :=
  (packed_digit _ _ _ _ _ (productRow_lt d a b hq) hi).eqTrans (productRow_at _ _ _ _ _)

theorem mul_act (d a b v : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] act q d (mul q d a b) v ≐ act q d a (act q d b v) := by
  refine digit_ext hq (act_lt _ _ _ hq) (act_lt _ _ _ hq) ?_
  ipra_enter [hi] with [hq] using [subst_digit,subst_act,subst_mul]
  refine (act_at _ _ hq hi).eqTrans (Prf.eqTrans ?_ (act_at _ _ hq hi).eqSymm)
  ipra_rw [mul_row _ _ hq hi,dot_comm] using [subst_dot,rem]
  exact (dot_transpose rows _ _ _ _ hq).eqSymm

theorem act_congr (q d a : PTm n) {x y : PTm n} (e : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] act q d a x ≐ act q d a y := by
  ipra_rw [e] using [subst_act]

theorem mul_assoc (d a b c : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] mul q d (mul q d a b) c ≐ mul q d a (mul q d b c) := by
  have pos := le_trans Common.one_le_two hq
  refine ext hq (mul_lt _ _ _ pos) (mul_lt _ _ _ pos) ?_
  unfold agrees
  ipra_enter [_hv] with [pos] using [subst_mul,subst_act,pw]
  refine (mul_act _ _ _ _ pos).eqTrans (Prf.eqTrans ?_ (mul_act _ _ _ _ pos).eqSymm)
  exact (mul_act _ _ _ _ pos).eqTrans (act_congr _ _ _ (mul_act _ _ _ _ pos).eqSymm)

#print axioms mul_act
#print axioms mul_assoc

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
