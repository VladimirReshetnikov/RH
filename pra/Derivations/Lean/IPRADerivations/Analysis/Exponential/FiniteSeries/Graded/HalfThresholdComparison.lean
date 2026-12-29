import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.HalfThresholdCredit

/-! # A common bound for two kinds of signed rows

The repeated component contributes only on selected rows. The other
rows have an integral discount J. Splitting the discount between b
and a separate term gives the same comparison in both cases. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.Analysis.GradedExponential

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {o : ZT n}
  {H P F k L a b i R s J c : PTm n}

def rowAllowance (H P k L a c : PTm n) :=
  two*H*(k*L*a+(two*P*L+one)*c)

def rowDiscount (H P k b i R s J : PTm n) :=
  two*H*(two*i+R*s+P*J)+k*b

ipra_subst rowAllowance
ipra_subst rowDiscount

theorem selected_comparison {S : PTm n} (hP : Γ ⊢[PRAAx] le one P)
    (power : Γ ⊢[PRAAx] P ≐ k*F) (scale : Γ ⊢[PRAAx] S ≐ P*s)
    (on : Γ ⊢[PRAAx] c ≐ one) (other : Γ ⊢[PRAAx] J ≐ zero)
    (bound : Γ ⊢[PRAAx] zle (ZT.ofNat (two*H)*(ZT.ofNat P*(o-ZT.ofNat one)+ZT.ofNat (two*P*i)+
      ZT.ofNat (one*R)*ZT.ofNat S)+ZT.ofNat (P*k*succ b)) (ZT.ofNat (two*H*P*k*L*(a+two*F)))) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (two*H)*o+ZT.ofNat (rowDiscount H P k b i R s J))
      (ZT.ofNat (rowAllowance H P k L a c)) := by
  apply IntOrder.zle_scale_cancel hP
  ipra_zle [rowDiscount,rowAllowance] zsl bound + 𝔞 (P*k)
    with 𝔞 (two*H*P*(two*P*L+one))*natEq on + 𝔞 (two*H*P*two*L)*natEq power +
      𝔞 (two*H*R)*natEq scale - 𝔞 (two*H*P*P)*natEq other

theorem discounted_comparison (a c : PTm n) (power : Γ ⊢[PRAAx] P ≐ k*F)
    (loss : Γ ⊢[PRAAx] b ≐ two*F*H*J)
    (bound : Γ ⊢[PRAAx] zle (o+ZT.ofNat (two*i+R*s+two*P*J)) (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (two*H)*o+ZT.ofNat (rowDiscount H P k b i R s J))
      (ZT.ofNat (rowAllowance H P k L a c)) := by
  ipra_zle [rowDiscount] 𝔞 (two*H)*zsl bound + 𝔞 (rowAllowance H P k L a c)
    with 𝔞 (two*H*J)*natEq power - 𝔞 k*natEq loss

/-- Replace the integral index with a multiple of the original loss.
The two copies of the index add two units to the selected-row fee. -/
theorem comparison_of_index {t : PTm n}
    (index : Γ ⊢[PRAAx] le (num 9*k*t*b) (two*H*(i+c)))
    (bound : Γ ⊢[PRAAx] zle (ZT.ofNat (two*H)*o+ZT.ofNat (rowDiscount H P k b i R s J))
      (ZT.ofNat (rowAllowance H P k L a c))) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (two*H)*o+
      ZT.ofNat (two*H*(R*s+P*J)+k*(one+num 18*t)*b))
      (ZT.ofNat (two*H*(k*L*a+(two*P*L+num 3)*c))) := by
  ipra_zle [rowDiscount,rowAllowance] zsl bound + 𝔞 two*sl index

#print axioms comparison_of_index
#print axioms selected_comparison
#print axioms discounted_comparison

end LeanProofs.IPRA.Analysis.GradedExponential
