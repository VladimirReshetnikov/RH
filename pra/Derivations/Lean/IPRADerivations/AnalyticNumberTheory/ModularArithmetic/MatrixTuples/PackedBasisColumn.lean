import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedLastRow

/-! # A scaled coordinate column and its image -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.SingleIndexSums (sum_supported_at)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (rem_of_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m d i j k a A K : PTm n}

private def basisEntry : PTm 3 := eqb (fstT (var 2)) (var 1) * sndT (var 2)

def basisColumn (p d j a : PTm n) := pack basisEntry p d one (pairT j a)

ipra_subst basisColumn [subst_pack]

theorem basisColumn_lt (d j a : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (basisColumn p d j a) (size p d one) := pack_lt _ _ _ _ hp

theorem basisColumn_at (j : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (ha : Γ ⊢[PRAAx] lt a p) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] entry p d (basisColumn p d j a) i zero ≐ eqb j i * a := by
  have e : Γ ⊢[PRAAx] inst3 basisEntry zero i (pairT j a) ≐ eqb j i * a := by ipra_eval [basisEntry]
  have h := le_congr (Γ := Γ) (.eqRefl _) (IPRA.one_mul _) (mul_le_mul_right a (Common.eqb_le_one j i))
  exact (pack_at _ _ hp hi (le_refl one)).eqTrans
    ((congrAp2 remF e (.eqRefl _)).eqTrans (rem_of_lt (Common.pos_of_one_le hp) (lt_of_le_of_lt h ha)))

theorem basisColumn_self (hp : Γ ⊢[PRAAx] le one p)
    (ha : Γ ⊢[PRAAx] lt a p) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] entry p d (basisColumn p d i a) i zero ≐ a :=
  (basisColumn_at _ hp ha hi).eqTrans
    ((congrMul (eqb_of_eq (.eqRefl _)) (.eqRefl _)).eqTrans (IPRA.one_mul _))

theorem basisColumn_other (hp : Γ ⊢[PRAAx] le one p)
    (ha : Γ ⊢[PRAAx] lt a p) (hi : Γ ⊢[PRAAx] lt i d) (ne : Γ ⊢[PRAAx] neg (j ≐ i)) :
    Γ ⊢[PRAAx] entry p d (basisColumn p d j a) i zero ≐ zero :=
  (basisColumn_at _ hp ha hi).eqTrans (mul_eq_zero_of_left (eqb_of_ne ne))

theorem dot_basis (m A i : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (ha : Γ ⊢[PRAAx] lt a p) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] dot p m d A (basisColumn p d j a) i zero ≐ entry p m A i j * a := by
  unfold dot
  refine (sum_supported_at _ hj ?_).eqTrans ((factor_at _ _ _ _ _ _ _ _).eqTrans
    (congrMul (.eqRefl _) (basisColumn_self hp ha hj)))
  ipra_enter [hk,ne] with [hp,ha] using [subst_args,subst_basisColumn]
  exact (factor_at _ _ _ _ _ _ _ _).eqTrans (mul_eq_zero_of_right (basisColumn_other hp ha hk ne))

theorem mul_basis_one (A : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] entry p m (mul p m d one A (basisColumn p d j one)) i zero ≐ entry p m A i j := by
  have u := le_trans Common.one_le_two hp
  exact (mul_at _ _ _ u hi (le_refl one)).eqTrans ((congrAp2 remF
    ((dot_basis _ _ _ u hp hj).eqTrans (Common.mul_one_right _)) (.eqRefl _)).eqTrans
      (rem_of_lt (Common.pos_of_one_le u) (entry_lt _ _ _ _ u)))

theorem unitLower_basis_last (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one d)
    (ha : Γ ⊢[PRAAx] lt a p) (h : Γ ⊢[PRAAx] unitLower p d K) :
    Γ ⊢[PRAAx] mul p d d one K (basisColumn p d (pred d) a) ≐ basisColumn p d (pred d) a := by
  have c := unitLower_last h hd
  have r := Common.pos_of_one_le hd
  refine ext hp (mul_lt _ _ _ _ _ hp) (basisColumn_lt _ _ _ hp) ?_
  unfold agree sameColumn
  ipra_enter [hz,hi] with [hp,ha,c,r] using [subst_entry,subst_basisColumn,subst_mul,subst_lowerColumn]
  ipra_rw [le_antisymm (Order.le_of_lt_succ hz) (zero_le _)] using [subst_entry]
  have b := Order.le_of_lt_succ (lt_congr (.eqRefl _) r hi)
  refine (mul_at _ _ _ hp hi (le_refl one)).eqTrans (Prf.eqTrans (congrAp2 remF ?_ (.eqRefl _))
    (rem_of_lt (Common.pos_of_one_le hp) (entry_lt _ _ _ _ hp)))
  exact (dot_basis _ _ _ hp ha (Common.pred_lt r)).eqTrans
    ((congrMul (lowerColumn_at c b) (.eqRefl _)).eqTrans (basisColumn_at _ hp ha hi).eqSymm)

#print axioms dot_basis
#print axioms unitLower_basis_last

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
