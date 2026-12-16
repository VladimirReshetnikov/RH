import IPRADerivations.Combinatorics.WeightedTests.SpreadFrameFactors
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mangoldt.HarmonicLambda
import IPRADerivations.Foundations.PowerTactics

/-! # Bounding the denominator of a frame product

For i ≤ l ≤ b, the clock comparison P ≤ b Q and i! ≤ b^i
cost at most 2 i f powers of b after the b^f in the numerator.
We multiply the bounds without dividing by any frame factor. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicLambda (fact_le_pow)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {P Q b k f ρ i l s : PTm n}

theorem bottom_le (f : PTm n) (hb : Γ ⊢[PRAAx] le one b) (cap : Γ ⊢[PRAAx] le P (b*Q))
    (hi : Γ ⊢[PRAAx] le i l) (hl : Γ ⊢[PRAAx] le l b) :
    Γ ⊢[PRAAx] le (inst2 bottom i (data P Q b f))
      (inst2 top i (data P Q b f)*pw b (two*l*f)) := by
  ipra_rw [bottom_at,top_at]
  have fact := le_trans (fact_le_pow i) (pw_le_pw i (le_trans hi hl))
  have row := Common.mul_le_mul (pw_le_pw (f*succ i) cap) (pw_le_pw f fact)
  refine le_trans row ?_
  exact le_congr (by ipra_pow_eq) (.eqRefl _) (mul_le_mul_left (pw Q (f*succ i)*pw b f)
    (pw_le_pw_exp hb (mul_le_mul_right f (mul_le_mul_left two hi))))

theorem segment_den_le (f : PTm n) (hb : Γ ⊢[PRAAx] le one b) (cap : Γ ⊢[PRAAx] le P (b*Q))
    (hs : Γ ⊢[PRAAx] le (k+s) l) (hl : Γ ⊢[PRAAx] le l b) :
    Γ ⊢[PRAAx] le (segment bottom (data P Q b f) k s)
      (segment top (data P Q b f) k s * pw b (two*l*f*s)) := by
  ipra_binduct_upto s using [subst_segment,subst_data]
  · unfold segment
    ipra_rw* [prod_zero,mul_zero,pw_zero]
    ipra_le!
  · ipra_step [ih,hi] with [hb,cap,hs,hl] using [subst_segment,subst_data]
    have row := bottom_le (Syn.shift f) hb cap (le_trans (add_le_add_left _ (le_of_lt hi)) hs) hl
    ipra_rw [segment_succ,segment_succ] using [subst_data]
    exact le_congr (.eqRefl _) (by ipra_pow_eq) (Common.mul_le_mul ih row)

theorem denProd_le (hb : Γ ⊢[PRAAx] le one b) (cap : Γ ⊢[PRAAx] le P (b*Q))
    (hk : Γ ⊢[PRAAx] le (k+(two*ρ+one)) b) :
    Γ ⊢[PRAAx] le (denProd P Q b k f ρ)
      (numProd P Q b k f ρ * pw b (two*(k+(two*ρ+one))*f*(two*ρ+one))) :=
  segment_den_le f hb cap (le_refl _) hk

#print axioms denProd_le

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame
