import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.FrobeniusProduct
import IPRADerivations.Foundations.ConstantRadixPacking

/-! A degree k monic over the polynomial field is represented
by k digits in base p^d, highest degree first. Slot zero of
the extended coefficient list is the implicit leading one. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Monic

open_ipra exports
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed subst_packed packed_lt packed_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def lower (p d w i : PTm n) := coef (pw p d) w i
def slot (p d w i : PTm n) :=
  eqb i zero + monus one (eqb i zero)*lower p d w (pred i)
def small (p d k w : PTm n) := lt w (pw (pw p d) k)

ipra_subst lower [subst_coef]
ipra_subst slot
ipra_subst small

variable {p d H w k : PTm n}

theorem lower_lt (h : Γ ⊢[PRAAx] valid p d H) (w i : PTm n) :
    Γ ⊢[PRAAx] lt (lower p d w i) (pw p d) :=
  coef_lt _ _ _ (zero_lt_pw (pos h) d)

theorem missing (h : Γ ⊢[PRAAx] valid p d H) (hw : Γ ⊢[PRAAx] small p d k w) :
    Γ ⊢[PRAAx] lower p d w k ≐ zero :=
  coef_high_zero (zero_lt_pw (pos h) d) hw (le_refl _)

theorem first_slot (p d w : PTm n) : Γ ⊢[PRAAx] slot p d w zero ≐ one := by
  unfold slot
  ipra_rw [eqb_of_eq (.eqRefl zero),monus_self,zero_mul,add_zero]

theorem next_slot (p d w i : PTm n) : Γ ⊢[PRAAx] slot p d w (succ i) ≐ lower p d w i := by
  unfold slot
  have nz : Γ ⊢[PRAAx] neg (succ i ≐ zero) := .impI (succ_ne_zero' _ .hyp0)
  ipra_rw [eqb_of_ne nz,monus_zero,one_mul,zero_add,pred_succ] using [subst_lower]

theorem slot_lt (h : Γ ⊢[PRAAx] valid p d H) (w i : PTm n) :
    Γ ⊢[PRAAx] lt (slot p d w i) (pw p d) := by
  ipra_cases (zero_or_succ i) as [z,s] with [h]
  · ipra_rw [z,first_slot] using [subst_slot]
    exact (identity h).andE₁
  · ipra_rw [s,next_slot] using [subst_slot]
    exact lower_lt h _ _

theorem ext (h : Γ ⊢[PRAAx] valid p d H) {v : PTm n}
    (hw : Γ ⊢[PRAAx] small p d k w) (hv : Γ ⊢[PRAAx] small p d k v)
    (e : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      lower (Syn.shift p) (Syn.shift d) (Syn.shift w) (var 0) ≐
      lower (Syn.shift p) (Syn.shift d) (Syn.shift v) (var 0))) :
    Γ ⊢[PRAAx] w ≐ v := by
  refine word_ext (zero_lt_pw (pos h) d) hw hv ?_
  simp only [Syn.shift,pw,subst_ap2]
  exact e.allOpen.wk.impE .hyp0

#print axioms missing
#print axioms first_slot
#print axioms next_slot
#print axioms slot_lt
#print axioms ext

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Monic
