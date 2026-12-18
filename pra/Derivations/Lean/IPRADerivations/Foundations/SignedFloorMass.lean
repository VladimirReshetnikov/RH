import IPRADerivations.Foundations.SignedFloor
import IPRADerivations.Core.SumTactics

/-! # Recover the raw positive numerator from a signed floor

The positive coordinate of the floor uses a translated dividend
which is at least the original positive numerator. The sum of those
numerators, restricted by any binary mask, therefore costs at most
one extra denominator per row above the rounded positive mass.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.SignedFloor

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {D N x : PTm n}

theorem numerator_le (a : ZT n) (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le a.pos (D * succ (zfloor a D).pos) :=
  le_trans (le_add_right _ _) (le_of_lt (Division.lt_mul_succ_quo
    (x := zfloorShift a D) (Common.pos_of_one_le hd)))

theorem numerator_mask (a : ZT n) {b t : PTm n} (hd : Γ ⊢[PRAAx] le one D)
    (hb : Γ ⊢[PRAAx] le b one) (ht : Γ ⊢[PRAAx] le (zfloor a D).pos t) :
    Γ ⊢[PRAAx] le (a.pos*b) (D*(t*b+one)) := by
  have h := numerator_le a hd
  ipra_le 𝔞 b * sl h + 𝔞 D * (𝔞 b * sl ht + sl hb)

theorem masked_numerator_bound (a : ZT 2) (b t : PTm 2) (hd : Γ ⊢[PRAAx] le one D)
    (bits : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (inst2 b (var 0) (Syn.shift x)) one))
    (test : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (zfloor (a.subst ![var 0,Syn.shift x]) (Syn.shift D)).pos (inst2 t (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] le (ap2 (sumF (a.pos*b)) N x) (D*(ap2 (sumF (t*b)) N x + N)) := by
  ipra_sum_lin on N [hi] with [hd]
  exact numerator_mask (a.subst ![var 0,Syn.shift x]) hd (bits.allOpen.wk.impE hi)
    (test.allOpen.wk.impE hi)

#print axioms numerator_le
#print axioms masked_numerator_bound

end LeanProofs.IPRA.Foundations.SignedFloor
