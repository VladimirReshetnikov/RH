import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadMassNeighbors

/-! A projective line over the residue field is normalized at the
last nonzero coordinate j. There are p^j choices for the lower
digits. Their consecutive blocks have endpoints (p^j−1)/(p−1).
The pivot is therefore recoverable from the label. -/

set_option autoImplicit false
set_option maxHeartbeats 380000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborLines

open_ipra
open SpreadMassNeighbors (lines)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def start (p j : PTm n) := quo (pred (pw p j)) (pred p)

def label (p j a : PTm n) := start p j+a

ipra_subst start
ipra_subst label

private theorem denominator (p : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] le one (pred p) :=
  Order.le_of_lt_succ (le_congr (.eqRefl _) (Common.pos_of_two_le hp) hp)

theorem step (p j : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (ih : Γ ⊢[PRAAx] pw p j ≐ succ (pred p*start p j)) :
    Γ ⊢[PRAAx] pw p (succ j) ≐ succ (pred p*(start p j+pw p j)) := by
  refine (pw_succ p j).eqTrans ((congrMul (.eqRefl _) (Common.pos_of_two_le hp)).eqTrans ?_)
  refine (show Γ ⊢[PRAAx] pw p j*succ (pred p) ≐ pred p*pw p j+pw p j
    from by ipra_ring).eqTrans ?_
  exact (congrAdd (.eqRefl _) ih).eqTrans (by ipra_ring)

theorem unscale (p j r : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (e : Γ ⊢[PRAAx] pw p j ≐ succ (pred p*r)) :
    Γ ⊢[PRAAx] start p j ≐ r :=
  Division.quo_eq_mul (Common.pos_of_one_le (denominator p hp))
    ((congrPred e).eqTrans (pred_succ _))

theorem exact_power (p j : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] pw p j ≐ succ (pred p*start p j) := by
  ipra_induct j using [subst_start]
  · have e : Γ ⊢[PRAAx] pw p zero ≐ succ (pred p*zero) :=
      (pw_zero _).eqTrans (congrSucc (mul_zero _).eqSymm)
    exact e.eqTrans (congrSucc (congrMul (.eqRefl _) (unscale _ _ _ hp e).eqSymm))
  · ipra_step [ih] with [hp] using [subst_start]
    have e := step _ _ hp ih
    exact e.eqTrans (congrSucc (congrMul (.eqRefl _) (unscale _ _ _ hp e).eqSymm))

theorem next (p j : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] start p (succ j) ≐ start p j+pw p j :=
  unscale _ _ _ hp (step p j hp (exact_power p j hp))

theorem mono (p j k : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] le j k) : Γ ⊢[PRAAx] le (start p j) (start p k) := by
  apply Common.mul_cancel_le (denominator p hp)
  exact Order.le_of_lt_succ (le_congr (exact_power p j hp) (exact_power p k hp)
    (pw_le_pw_exp (le_trans Common.one_le_two hp) h))

theorem below (p j a k : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] lt j k) (ha : Γ ⊢[PRAAx] lt a (pw p j)) :
    Γ ⊢[PRAAx] lt (label p j a) (start p k) := by
  refine lt_of_lt_of_le ?_ (mono p (succ j) k hp hj)
  unfold label
  ipra_rw [next _ _ hp]
  ipra_le sl ha

theorem fits (p i j a : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] le j i) (ha : Γ ⊢[PRAAx] lt a (pw p j)) :
    Γ ⊢[PRAAx] lt (label p j a) (lines p i) :=
  below _ _ _ _ hp (Common.succ_le_succ hj) ha

theorem ordered (p j a k b : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (ha : Γ ⊢[PRAAx] lt a (pw p j))
    (same : Γ ⊢[PRAAx] label p j a ≐ label p k b) :
    Γ ⊢[PRAAx] le k j := by
  ipra_rcases lt_or_le j k as bad | good with [ha,hp,same]
  · exact le_lt_absurd _ (le_congr (.eqRefl _) same.eqSymm (le_add_right _ _))
      (below p j a k hp bad ha)
  · exact good

theorem unique (p j a k b : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (ha : Γ ⊢[PRAAx] lt a (pw p j)) (hb : Γ ⊢[PRAAx] lt b (pw p k))
    (same : Γ ⊢[PRAAx] label p j a ≐ label p k b) :
    Γ ⊢[PRAAx] (j ≐ k) ⋏ (a ≐ b) := by
  have e := le_antisymm (ordered _ _ _ _ _ hp hb same.eqSymm) (ordered _ _ _ _ _ hp ha same)
  unfold label at same
  ipra_rw [e] at same using [subst_start]
  exact .andI e (add_left_cancel same)

#print axioms fits
#print axioms unique

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborLines
