import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.MonicPadding
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.PrimeField

/-! Apply Frobenius to each stored coefficient. Both the leading
one and the zero tail of the extended list are preserved. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Monic

open_ipra exports
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed subst_packed packed_lt packed_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def twistBody : PTm 2 :=
  let p := fstT (var 1)
  let d := fstT (sndT (var 1))
  let H := fstT (sndT (sndT (var 1)))
  let w := sndT (sndT (sndT (var 1)))
  power p d H (lower p d w (var 0)) p

def twist (p d H k w : PTm n) := packed twistBody k (args p d H w) (pw p d)
ipra_subst twist [subst_packed]

private theorem twist_read (p d H w i : PTm n) :
    Γ ⊢[PRAAx] inst2 twistBody i (args p d H w) ≐ power p d H (lower p d w i) p := by
  unfold args
  ipra_eval [twistBody,subst_power,subst_lower]

variable {p d H k w i : PTm n}

private theorem twist_bound (h : Γ ⊢[PRAAx] valid p d H) (w k : PTm n) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      lt (inst2 twistBody (var 0) (Syn.shift (args p d H w))) (Syn.shift (pw p d))) := by
  ipra_enter [hi] with [h] using [subst_args,subst_valid]
  exact lt_congr (twist_read _ _ _ _ _).eqSymm (.eqRefl _) (power_lt h _ _)

theorem twist_small (h : Γ ⊢[PRAAx] valid p d H) (k w : PTm n) :
    Γ ⊢[PRAAx] small p d k (twist p d H k w) :=
  packed_lt _ _ _ _ (twist_bound h w k)

theorem twist_at (h : Γ ⊢[PRAAx] valid p d H) (w : PTm n) (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] lower p d (twist p d H k w) i ≐ power p d H (lower p d w i) p :=
  (packed_digit _ _ _ _ _ (twist_bound h w k) hi).eqTrans (twist_read _ _ _ _ _)

theorem twist_all (h : Γ ⊢[PRAAx] valid p d H) (hw : Γ ⊢[PRAAx] small p d k w) (i : PTm n) :
    Γ ⊢[PRAAx] lower p d (twist p d H k w) i ≐ power p d H (lower p d w i) p := by
  ipra_cases (lt_or_le i k) as [inside,high] with [h,hw]
  · exact twist_at h _ inside
  · ipra_rw [outside h (twist_small h _ _) high,outside h hw high] using [subst_power]
    exact (scalar_fixed h (pos h)).eqSymm

theorem twist_slot (h : Γ ⊢[PRAAx] valid p d H) (hw : Γ ⊢[PRAAx] small p d k w) (i : PTm n) :
    Γ ⊢[PRAAx] slot p d (twist p d H k w) i ≐ power p d H (slot p d w i) p := by
  ipra_cases (zero_or_succ i) as [z,s] with [h,hw]
  · ipra_rw [z,first_slot,first_slot,one_power h] using [subst_slot,subst_power]
  · ipra_rw [s,next_slot,next_slot] using [subst_slot,subst_power]
    exact twist_all h hw _

theorem twist_empty (h : Γ ⊢[PRAAx] valid p d H) (w : PTm n) :
    Γ ⊢[PRAAx] twist p d H zero w ≐ zero := by
  have t := twist_small h zero w
  unfold small at t
  ipra_rw [pw_zero] at t
  exact le_antisymm (Order.le_of_lt_succ t) (zero_le _)

#print axioms twist_small
#print axioms twist_all
#print axioms twist_slot
#print axioms twist_empty

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Monic
