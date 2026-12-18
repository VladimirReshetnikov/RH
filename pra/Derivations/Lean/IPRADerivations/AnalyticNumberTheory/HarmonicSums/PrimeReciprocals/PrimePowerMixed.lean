import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.PrimePowerRoot
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.PrimePowerDyadic

/-! # Common integer for fractional and dyadic prime losses

The charge at p is c times (L/k times the valuation of A, plus
the valuation of B, plus u/2^p). Combine the three charges before
rounding down. Taking a power divisor after combining the inputs
avoids a rounding loss at every prime. -/

set_option autoImplicit false
set_option maxHeartbeats 960000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimePowerDyadic

open_ipra
open LeanProofs.IPRA.Analysis.RationalScaleValuation (val_power)
open Primes (prime)
open Valuation (val)
open ValuationMul (val_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N p A B k X Y Z : PTm n}

def mixed (N A B L k u c : PTm n) :=
  PrimePowerRoot.product N (allowance N (pw A L * pw B k) c (c*k*u)) k

def cap (p A B L k u c : PTm n) :=
  quo (c*(L*val p A+k*val p B) + quo (c*k*u) (pw two p)) k

ipra_subst mixed [PrimePowerRoot.subst_product,subst_allowance]

theorem mixed_pos (N A B L k u c : PTm n) :
    Γ ⊢[PRAAx] le one (mixed N A B L k u c) :=
  PrimePowerRoot.positive _ _ _

theorem mixed_value (L k u c : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] lt p N) (ha : Γ ⊢[PRAAx] le one A) (hb : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] val p (mixed N A B L k u c) ≐ cap p A B L k u c := by
  have al := pw_one_le ha L
  have bk := pw_one_le hb k
  have e := (val_mul hp (Common.pos_of_one_le al) (Common.pos_of_one_le bk)).eqTrans
    (congrAdd (val_power p A L hp ha) (val_power p B k hp hb))
  exact (PrimePowerRoot.valuation _ k hp hn).eqTrans (congrAp2 quoF
    ((allowance_value c (c*k*u) hp hn (Common.one_le_mul _ _ al bk)).eqTrans
      (congrAdd (congrMul (.eqRefl c) e) (.eqRefl _))) (.eqRefl k))

theorem mixed_small (N L u c : PTm n) (hk : Γ ⊢[PRAAx] le one k)
    (ha : Γ ⊢[PRAAx] le one A) (hb : Γ ⊢[PRAAx] le one B)
    (xa : Γ ⊢[PRAAx] le A (pw two X)) (yb : Γ ⊢[PRAAx] le B (pw two Y))
    (bits : Γ ⊢[PRAAx] le (L*X+k*(Y+two*u)) (k*Z)) :
    Γ ⊢[PRAAx] le (mixed N A B L k u c) (pw two (c*Z)) := by
  have smallH : Γ ⊢[PRAAx] le (pw A L*pw B k) (pw two (X*L+Y*k)) := by
    exact le_congr (.eqRefl _) (pw_add _ _ _).eqSymm (Common.mul_le_mul
      (le_congr (.eqRefl _) (pw_pow _ _ _) (pw_le_pw _ xa))
      (le_congr (.eqRefl _) (pw_pow _ _ _) (pw_le_pw _ yb)))
  have pos := allowance_pos N c (c*k*u) (Common.one_le_mul _ _ (pw_one_le ha L) (pw_one_le hb k))
  refine PrimePowerRoot.small N pos hk
    (le_trans (allowance_small _ _ _ smallH) (pw_le_pw_exp Common.one_le_two ?_))
  ipra_le 𝔞 c*sl bits

#print axioms mixed_value
#print axioms mixed_small

end LeanProofs.IPRA.AnalyticNumberTheory.PrimePowerDyadic
