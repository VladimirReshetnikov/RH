import IPRADerivations.Foundations.SumFlatten
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.RewriteTactics

/-! The four allocation slots for the original allowed-loss sum.
A slot of coordinate (c) carries (T F/c) with the exact
factorial quotient and the designated target prime. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPrimeLossSlots

open_ipra
open LeanProofs.IPRA.Foundations.SumFlatten (decode flB inst2_flB)
open LeanProofs.IPRA.Common (pos_of_one_le succ_pos)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (m P T F : PTm n) :=
  pairT (num 4) (pairT (pairT m P) (pairT T F))

def code (c r : PTm n) := pred c*num 4+r

def route (m P c r : PTm n) :=
  eqb r zero*P+eqb r one*pred (m*c)+eqb r two*c+eqb r (num 3)*succ (m*c)

private def targetBody : PTm 3 :=
  route (fstT (fstT (var 2))) (sndT (fstT (var 2))) (succ (var 0)) (var 1)

private def weightBody : PTm 3 :=
  fstT (sndT (var 2))*quo (sndT (sndT (var 2))) (succ (var 0))

def target : PTm 2 := flB targetBody
def weight : PTm 2 := flB weightBody

ipra_subst route [subst_eqb]

theorem code_bound (c r N : PTm n) (hc : Γ ⊢[PRAAx] le one c)
    (small : Γ ⊢[PRAAx] le c N) (hr : Γ ⊢[PRAAx] lt r (num 4)) :
    Γ ⊢[PRAAx] lt (code c r) (N*num 4) := by
  have d : Γ ⊢[PRAAx] le (succ (pred c)) N :=
    le_congr (pos_of_one_le hc) (.eqRefl _) small
  have row : Γ ⊢[PRAAx] lt (code c r) (succ (pred c)*num 4) := by
    unfold code
    exact le_congr (add_succ (pred c*num 4) r) (by ipra_ring)
      (add_le_add_left (pred c*num 4) hr)
  exact lt_of_lt_of_le row (mul_le_mul_right (num 4) d)

private theorem code_decode (m P T F c r : PTm n) (hc : Γ ⊢[PRAAx] le one c)
    (hr : Γ ⊢[PRAAx] lt r (num 4)) :
    Γ ⊢[PRAAx] (succ (quo (code c r) (fstT (data m P T F))) ≐ c) ⋏
      (rem (code c r) (fstT (data m P T F)) ≐ r) := by
  have read := fst_pair (Γ := Γ) (num 4) (pairT (pairT m P) (pairT T F))
  have d := decode (A := pred c) (M := num 4) (succ_pos (num 3)) hr
  exact .andI ((congrSucc ((congrAp2 quoF (.eqRefl _) read).eqTrans d.andE₁)).eqTrans
    (pos_of_one_le hc).eqSymm)
    ((congrAp2 remF (.eqRefl _) read).eqTrans d.andE₂)

theorem target_at (m P T F c r : PTm n) (hc : Γ ⊢[PRAAx] le one c)
    (hr : Γ ⊢[PRAAx] lt r (num 4)) :
    Γ ⊢[PRAAx] inst2 target (code c r) (data m P T F) ≐ route m P c r := by
  have pair := (congrFst (snd_pair (Γ := Γ) (num 4) (pairT (pairT m P) (pairT T F)))).eqTrans
    (fst_pair (pairT m P) (pairT T F))
  have d := code_decode m P T F c r hc hr
  rw [target,inst2_flB]
  simp only [targetBody,inst3,subst_route,subst_fstT,subst_sndT,Syn.subst_var,PTm.subst_succ,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  unfold data at d ⊢
  ipra_congr (route (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [(congrFst pair).eqTrans (fst_pair m P), (congrSnd pair).eqTrans (snd_pair m P),
      d.andE₁,d.andE₂] using [subst_route]

theorem weight_at (m P T F c r : PTm n) (hc : Γ ⊢[PRAAx] le one c)
    (hr : Γ ⊢[PRAAx] lt r (num 4)) :
    Γ ⊢[PRAAx] inst2 weight (code c r) (data m P T F) ≐ T*quo F c := by
  have pair := (congrSnd (snd_pair (Γ := Γ) (num 4) (pairT (pairT m P) (pairT T F)))).eqTrans
    (snd_pair (pairT m P) (pairT T F))
  have d := code_decode m P T F c r hc hr
  rw [weight,inst2_flB]
  simp only [weightBody,inst3,quo,subst_ap2,subst_fstT,subst_sndT,PTm.subst_mul,Syn.subst_var,PTm.subst_succ,
    Matrix.cons_val_zero,Matrix.cons_val_two]
  exact congrMul ((congrFst pair).eqTrans (fst_pair T F))
    (congrAp2 quoF ((congrSnd pair).eqTrans (snd_pair T F)) d.andE₁)

theorem route_level (m P c : PTm n) : Γ ⊢[PRAAx] route m P c zero ≐ P := by
  unfold route
  ipra_rw [eqb_of_eq (.eqRefl zero),
    eqb_zero_of_lt (show Γ ⊢[PRAAx] lt zero one by ipra_le!),
    eqb_zero_of_lt (show Γ ⊢[PRAAx] lt zero two by ipra_le!),
    eqb_zero_of_lt (show Γ ⊢[PRAAx] lt zero (num 3) by ipra_le!)]
  ipra_ring

theorem route_below (m P c : PTm n) : Γ ⊢[PRAAx] route m P c one ≐ pred (m*c) := by
  unfold route
  ipra_rw [eqb_zero_of_gt (show Γ ⊢[PRAAx] lt zero one by ipra_le!),eqb_of_eq (.eqRefl one),
    eqb_zero_of_lt (show Γ ⊢[PRAAx] lt one two by ipra_le!),
    eqb_zero_of_lt (show Γ ⊢[PRAAx] lt one (num 3) by ipra_le!)]
  ipra_ring

theorem route_regular (m P c : PTm n) : Γ ⊢[PRAAx] route m P c two ≐ c := by
  unfold route
  ipra_rw [eqb_zero_of_gt (show Γ ⊢[PRAAx] lt zero two by ipra_le!),
    eqb_zero_of_gt (show Γ ⊢[PRAAx] lt one two by ipra_le!),eqb_of_eq (.eqRefl two),
    eqb_zero_of_lt (show Γ ⊢[PRAAx] lt two (num 3) by ipra_le!)]
  ipra_ring

theorem route_above (m P c : PTm n) : Γ ⊢[PRAAx] route m P c (num 3) ≐ succ (m*c) := by
  unfold route
  ipra_rw [eqb_zero_of_gt (show Γ ⊢[PRAAx] lt zero (num 3) by ipra_le!),
    eqb_zero_of_gt (show Γ ⊢[PRAAx] lt one (num 3) by ipra_le!),
    eqb_zero_of_gt (show Γ ⊢[PRAAx] lt two (num 3) by ipra_le!),eqb_of_eq (.eqRefl (num 3))]
  ipra_ring

#print axioms target_at
#print axioms weight_at
#print axioms code_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPrimeLossSlots
