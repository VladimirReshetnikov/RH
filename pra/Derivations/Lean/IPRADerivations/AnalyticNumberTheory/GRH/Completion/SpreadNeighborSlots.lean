import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadMassTransports

/-! Reversible slot arithmetic for an oriented mark. A group of
order a and weight s has a·s=K. In a block of K copies of a mark
write r=s·α+δ. The orientation α selects the reverse label. For
the automorphism β in the transport test send the copy to slot
a·δ+β in the block of the image g. The inverse knows the original
mark and α from the inverse transport for g. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSlots

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def mark (K P : PTm n) := quo P K

def offset (K P : PTm n) := rem P K

def action (K P s : PTm n) := quo (offset K P) s

def slot (K P s a b : PTm n) := a * rem (offset K P) s + b

def send (K P s a b g : PTm n) := K*g + slot K P s a b

def recover (K s a code image : PTm n) :=
  pairT (K*fstT image + (s*sndT image + quo (rem code K) a)) (rem (rem code K) a)

ipra_subst mark
ipra_subst offset
ipra_subst action [subst_offset]
ipra_subst slot [subst_offset]
ipra_subst send [subst_slot]
ipra_subst recover

theorem mark_lt {K P M : PTm n} (hK : Γ ⊢[PRAAx] le one K)
    (hP : Γ ⊢[PRAAx] lt P (K*M)) : Γ ⊢[PRAAx] lt (mark K P) M :=
  Division.quo_lt_of_lt_mul (Common.pos_of_one_le hK) hP

theorem active {K P s : PTm n} (hK : Γ ⊢[PRAAx] le one K) (hs : Γ ⊢[PRAAx] le one s) :
    Γ ⊢[PRAAx] lt (s*action K P s) K :=
  lt_of_le_of_lt (Division.mul_quo_le (Common.pos_of_one_le hs))
    (div_mod_at (Common.pos_of_one_le hK)).andE₂

theorem slot_lt {K P s a b : PTm n} (hs : Γ ⊢[PRAAx] le one s)
    (weight : Γ ⊢[PRAAx] s*a ≐ K) (hb : Γ ⊢[PRAAx] lt b a) :
    Γ ⊢[PRAAx] lt (slot K P s a b) K :=
  lt_congr (congrAdd (mul_comm _ _) (.eqRefl _)) weight
    (Order.mul_add_lt_mul (div_mod_at (Common.pos_of_one_le hs)).andE₂ hb)

theorem send_lt {K P s a b g B : PTm n} (hs : Γ ⊢[PRAAx] le one s)
    (weight : Γ ⊢[PRAAx] s*a ≐ K) (hb : Γ ⊢[PRAAx] lt b a) (hg : Γ ⊢[PRAAx] lt g B) :
    Γ ⊢[PRAAx] lt (send K P s a b g) (K*B) :=
  lt_congr (congrAdd (mul_comm _ _) (.eqRefl _)) (mul_comm _ _)
    (Order.mul_add_lt_mul hg (slot_lt hs weight hb))

theorem read {K P s a b g : PTm n} (hK : Γ ⊢[PRAAx] le one K)
    (hs : Γ ⊢[PRAAx] le one s) (weight : Γ ⊢[PRAAx] s*a ≐ K) (hb : Γ ⊢[PRAAx] lt b a) :
    Γ ⊢[PRAAx] quo (send K P s a b g) K ≐ g :=
  (div_mod_unique_at (Common.pos_of_one_le hK) (.eqRefl _) (slot_lt hs weight hb)).andE₁

theorem decode {K P s a b g image : PTm n} (hK : Γ ⊢[PRAAx] le one K)
    (hs : Γ ⊢[PRAAx] le one s) (ha : Γ ⊢[PRAAx] le one a)
    (weight : Γ ⊢[PRAAx] s*a ≐ K) (hb : Γ ⊢[PRAAx] lt b a)
    (e : Γ ⊢[PRAAx] image ≐ pairT (mark K P) (action K P s)) :
    Γ ⊢[PRAAx] recover K s a (send K P s a b g) image ≐ pairT P b := by
  have small : Γ ⊢[PRAAx] lt (slot K P s a b) K := slot_lt hs weight hb
  have r : Γ ⊢[PRAAx] rem (send K P s a b g) K ≐ slot K P s a b :=
    (div_mod_unique_at (Common.pos_of_one_le hK) (.eqRefl _) small).andE₂
  have d := div_mod_unique_at (Common.pos_of_one_le ha) r hb
  unfold recover
  ipra_rw [e,fst_pair,snd_pair,d.andE₁,d.andE₂]
  exact congrPairT ((congrAdd (.eqRefl _)
    (div_mod_at (Common.pos_of_one_le hs)).andE₁.eqSymm).eqTrans
      (div_mod_at (Common.pos_of_one_le hK)).andE₁.eqSymm) (.eqRefl _)

#print axioms send_lt
#print axioms decode

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSlots
