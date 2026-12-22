import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.ValuationFloor
import IPRADerivations.Foundations.SignedCeilings

/-! # A signed selector bound from a weighted family

The positive columns pay the principal fee. A separate initial
column may cost up to PZ. The weighted total is allowed to use
B more columns than the available degree. Both charges are paid
inside the same signed ceiling. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.Analysis.GradedExponential

open_ipra
open LeanProofs.IPRA.Foundations.SignedFloor (zceil zceil_le_zceil_of_mul_le_mul)
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open ExponentialScales (scales)
open RationalPrimeValuation (value nonzero)
open RationalArithmetic (multiply)

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- A signed lower estimate at scale K can be rounded up before the
integral costs are charged. No divisibility between K and p^J is needed. -/
theorem scaled_le_selector_ceiling (p J D I C d cost w fees K : PTm k) (A : ZT k)
    (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] scales p D I C)
    (hK : Γ ⊢[PRAAx] le one K)
    (budget : Γ ⊢[PRAAx] zle (ZT.ofNat (pw p J)*A)
      (ZT.ofNat K*(ZT.ofNat (pw p J*monus C one*d) - ZT.ofNat (I*fees)))) :
    Γ ⊢[PRAAx] zle (zceil A (K*D) - ZT.ofNat (w+cost))
      (selectorCeiling p J D I C d cost w fees) := by
  have pos := Common.one_le_mul _ _ (pw_one_le (le_trans Common.one_le_two hp.andE₁) J) hs.andE₁
  have bound := zceil_le_zceil_of_mul_le_mul (a := A)
    (b := ZT.ofNat (pw p J*monus C one*d) - ZT.ofNat (I*fees))
    (Common.one_le_mul _ _ hK hs.andE₁) pos
    (by ipra_zle 𝔞 D * zsl budget)
  exact IntOrder.zle_add bound (IntOrder.zle_refl (-ZT.ofNat (w+cost)))

/-- The rational multiplier contributes its valuation after rounding. -/
theorem priced_product_scaled_ceiling (p J D I C d cost w fees K c y : PTm k) (A : ZT k) :
    Γ ⊢[PRAAx] prime p ⟶ scales p D I C ⟶ le one K ⟶
      zle (ZT.ofNat (pw p J)*A)
        (ZT.ofNat K*(ZT.ofNat (pw p J*monus C one*d) - ZT.ofNat (I*fees))) ⟶
      (nonzero y ⟶ clearedEstimate p J D I C d cost w fees y) ⟶
      RationalPrimeSumFloor.atLeast p
        (value p c + (zceil A (K*D) - ZT.ofNat (w+cost))) (multiply c y) := by
  unfold RationalPrimeSumFloor.atLeast
  ipra_enter [hp,hs,hK,budget,est,nz]
  have low := scaled_le_selector_ceiling p J D I C d cost w fees K A hp hs hK budget
  have prod := (((priced_product_ceiling p J D I C d cost w fees c y).impE hp).impE hs).impE est
  exact IntOrder.zle_trans (IntOrder.zle_add (IntOrder.zle_refl _) low) (prod.impE nz)

#print axioms scaled_le_selector_ceiling
#print axioms priced_product_scaled_ceiling

def netAllowance (D I C K G S U B Z : PTm k) : ZT k :=
  ZT.ofNat (D*(G+S)) - ZT.ofNat (D*U + K*(monus C one*B + I*Z))

ipra_subst netAllowance [ZT.subst_sub,ZT.subst_ofNat]

/-- Enclose the two adjustments in opposite directions before rounding. -/
theorem net_allowance_mono {D I C K G S U B Z S' U' : PTm k}
    (gain : Γ ⊢[PRAAx] le S S') (loss : Γ ⊢[PRAAx] le U' U) :
    Γ ⊢[PRAAx] zle (netAllowance D I C K G S U B Z)
      (netAllowance D I C K G S' U' B Z) := by
  unfold netAllowance
  ipra_zle 𝔞 D * sl gain + 𝔞 D * sl loss

/-- P is the clearing power, R the sum of the positive column
weights, and H the sum of the site heights. No sign condition
on the net numerator is needed. -/
theorem net_allowance {D I C K P G S U B Z fees principal degree R H : PTm k}
    (balance : Γ ⊢[PRAAx] le (D*P*(G+S) + K*I*principal) (K*I*R*H + D*P*U))
    (geom : Γ ⊢[PRAAx] le (I*R) (monus C one*P))
    (mass : Γ ⊢[PRAAx] le H (degree+B))
    (bill : Γ ⊢[PRAAx] le fees (P*Z+principal)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat P*netAllowance D I C K G S U B Z)
      (ZT.ofNat K*(ZT.ofNat (P*monus C one*degree) - ZT.ofNat (I*fees))) := by
  unfold netAllowance
  ipra_zle sl balance + 𝔞 (K*H)*sl geom + 𝔞 (K*P*monus C one)*sl mass + 𝔞 (K*I)*sl bill

theorem weighted_selector {p J D I C degree cost w fees K G S U B Z principal R H : PTm k}
    (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] scales p D I C)
    (hK : Γ ⊢[PRAAx] le one K)
    (balance : Γ ⊢[PRAAx] le (D*pw p J*(G+S) + K*I*principal) (K*I*R*H + D*pw p J*U))
    (geom : Γ ⊢[PRAAx] le (I*R) (monus C one*pw p J))
    (mass : Γ ⊢[PRAAx] le H (degree+B))
    (bill : Γ ⊢[PRAAx] le fees (pw p J*Z+principal)) :
    Γ ⊢[PRAAx] zle (zceil (netAllowance D I C K G S U B Z) (K*D) - ZT.ofNat (w+cost))
      (selectorCeiling p J D I C degree cost w fees) :=
  scaled_le_selector_ceiling _ _ _ _ _ _ _ _ _ _ _ hp hs hK (net_allowance balance geom mass bill)

#print axioms net_allowance_mono
#print axioms net_allowance
#print axioms weighted_selector

end LeanProofs.IPRA.Analysis.GradedExponential
