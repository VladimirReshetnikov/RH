import IPRADerivations.Combinatorics.WeightedTests.SpreadCoordinateTranspose
import IPRADerivations.Combinatorics.WeightedTests.SpreadResidueSeparation

/-! # Square residue matrices as single integers

Store one base-q vector per row in radix q^d. The identity has the
powers of q as its rows. The action on those vectors reads individual
entries, so the action determines the entire bounded code. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded

open_ipra
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed subst_packed packed_lt packed_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {q d a b v i j : PTm n}

def size (q d : PTm n) := pw (pw q d) d
def rows : PTm 2 := digit (fstT (var 1)) (sndT (var 1)) (var 0)
def act (q d a v : PTm n) := matVec rows q d v (pairT (pw q d) a)
def identity (q d : PTm n) := packed (pw (var 1) (var 0)) d q (pw q d)

ipra_subst size [pw]
ipra_subst act [subst_matVec,pw]
ipra_subst identity [subst_packed,pw]

theorem act_lt (d a v : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] lt (act q d a v) (pw q d) := matVec_lt _ _ _ _ hq

theorem rows_at (r a i : PTm n) :
    Γ ⊢[PRAAx] inst2 rows i (pairT r a) ≐ digit r a i := by
  ipra_eval [rows,subst_digit]

theorem act_at (a v : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] digit q (act q d a v) i ≐ rem (dot q d (digit (pw q d) a i) v) q := by
  refine (matVec_at _ _ _ hq hi).eqTrans ?_
  ipra_rw [rows_at] using [subst_dot,rem]

private theorem power_at (q i : PTm n) :
    Γ ⊢[PRAAx] inst2 (pw (var 1) (var 0)) i q ≐ pw q i := by
  ipra_eval [pw]

private theorem powers_lt (d : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift d) ⟶
      lt (inst2 (pw (var 1) (var 0)) (var 0) (Syn.shift q)) (Syn.shift (pw q d))) := by
  ipra_enter [hi] with [hq] using [pw]
  exact lt_congr (power_at _ _).eqSymm (.eqRefl _) (basis_lt hq hi)

theorem identity_lt (d : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] lt (identity q d) (size q d) := packed_lt _ _ _ _ (powers_lt d hq)

theorem identity_act (hq : Γ ⊢[PRAAx] le two q) (hv : Γ ⊢[PRAAx] lt v (pw q d)) :
    Γ ⊢[PRAAx] act q d (identity q d) v ≐ v := by
  have pos := le_trans Common.one_le_two hq
  refine digit_ext pos (act_lt _ _ _ pos) hv ?_
  ipra_enter [hi] with [hq,pos] using [subst_digit,subst_act,subst_identity]
  refine (act_at _ _ pos hi).eqTrans ?_
  have e := (packed_digit _ _ _ _ _ (powers_lt _ hq) hi).eqTrans (power_at _ _)
  change _ ⊢[PRAAx] digit (pw _ _) (identity _ _) _ ≐ pw _ _ at e
  ipra_rw [e,dot_basis _ hq hi] using [subst_dot,rem]
  exact Division.rem_idempotent (Common.pos_of_two_le hq)

theorem entry (a : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] digit q (act q d a (pw q j)) i ≐ digit q (digit (pw q d) a i) j := by
  refine (act_at _ _ (le_trans Common.one_le_two hq) hi).eqTrans ?_
  ipra_rw [dot_comm,dot_basis _ hq hj] using [rem]
  exact Division.rem_idempotent (Common.pos_of_two_le hq)

def agrees (q d a b : PTm n) := Fm.all (lt (var 0) (pw (Syn.shift q) (Syn.shift d)) ⟶
  act (Syn.shift q) (Syn.shift d) (Syn.shift a) (var 0) ≐
    act (Syn.shift q) (Syn.shift d) (Syn.shift b) (var 0))

ipra_subst agrees [Syn.shift_subst,Syn.subst_shift,subst_act,pw]

theorem agrees_at (h : Γ ⊢[PRAAx] agrees q d a b) (hv : Γ ⊢[PRAAx] lt v (pw q d)) :
    Γ ⊢[PRAAx] act q d a v ≐ act q d b v := by
  ipra_elim h at v with [hv] using [agrees,subst_act,pw]

theorem ext (hq : Γ ⊢[PRAAx] le two q) (ha : Γ ⊢[PRAAx] lt a (size q d))
    (hb : Γ ⊢[PRAAx] lt b (size q d)) (h : Γ ⊢[PRAAx] agrees q d a b) :
    Γ ⊢[PRAAx] a ≐ b := by
  have pos := le_trans Common.one_le_two hq
  have base := Common.pos_of_one_le (pw_one_le pos d)
  refine digit_ext (pw_one_le pos d) ha hb ?_
  ipra_enter [hi] with [hq,pos,base,h] using [subst_digit,subst_agrees,pw]
  refine digit_ext pos (div_mod_at base).andE₂ (div_mod_at base).andE₂ ?_
  ipra_enter [hj] with [hq,h,hi] using [subst_digit,subst_agrees,pw]
  refine (entry _ hq hi hj).eqSymm.eqTrans (Prf.eqTrans ?_ (entry _ hq hi hj))
  ipra_rw [agrees_at h (basis_lt hq hj)] using [subst_digit]

#print axioms identity_act
#print axioms ext

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
