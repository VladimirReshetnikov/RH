import IPRADerivations.Combinatorics.WeightedTests.SpreadLinkExponent
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mangoldt.HarmonicLambda

/-! # A bound for the coordinate and factorial factors

The power of four keeps the size condition integral. It allows
a further three quarters of a power per place and rank for the
comparison of masses and degrees. -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicLambda (fact_le_pow)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkRatio (scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {x k b C f a t : PTm n}

theorem coordinate_size (hx : Γ ⊢[PRAAx] le two x) (hk : Γ ⊢[PRAAx] le k (pw x (num 6)))
    (hb : Γ ⊢[PRAAx] le (pw x (num 53)) b) :
    Γ ⊢[PRAAx] le (pw ((k + x*b)*k) (num 4)) (pw b (num 5)) := by
  have hp := le_trans Common.one_le_two hx
  have kb := le_trans hk (le_trans (pw_le_pw_exp hp (by ipra_le!)) hb)
  have base : Γ ⊢[PRAAx] le (k + x*b) (x*x*b) := by
    have u : Γ ⊢[PRAAx] le (one+x) (x*x) := by ipra_le! with [hx]
    exact le_trans (Common.add_le_add kb (le_refl _))
      (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right b u))
  have cost := le_trans (pw_le_pw_exp hp (by ipra_le! : Γ ⊢[PRAAx] le (num 32) (num 53))) hb
  refine le_trans (pw_le_pw (num 4) (Common.mul_le_mul base hk)) ?_
  exact le_congr (by ipra_pow_eq) (by ipra_pow_eq) (mul_le_mul_right (pw b (num 4)) cost)

theorem coordinate_price (hk : Γ ⊢[PRAAx] le one k) (hb : Γ ⊢[PRAAx] le one b)
    (coord : Γ ⊢[PRAAx] le C (pw (k+a) (k*f)))
    (size : Γ ⊢[PRAAx] le (pw ((k+a)*k) (num 4)) (pw b (num 5)))
    (room : Γ ⊢[PRAAx] le (num 4*t) (num 3*(k*f))) :
    Γ ⊢[PRAAx] le (scale k f C * pw b t) (pw b (two*(k*f))) := by
  have predLe : Γ ⊢[PRAAx] le (pred k) k :=
    le_congr ((monus_succ _ zero).eqTrans (congrPred (monus_zero _))) (.eqRefl _)
      (Common.monus_le_self _ one)
  have fac := le_trans (fact_le_pow (pred k))
    (le_trans (pw_le_pw (pred k) predLe) (pw_le_pw_exp hk predLe))
  have bound : Γ ⊢[PRAAx] le (scale k f C) (pw ((k+a)*k) (k*f)) :=
    le_congr (.eqRefl _) (by ipra_pow_eq) (Common.mul_le_mul coord (pw_le_pw f fac))
  apply PowerTactics.pt_le_of_pw_le_pw (show Γ ⊢[PRAAx] le one (num 4) by ipra_le!)
  refine le_trans (pw_le_pw _ (mul_le_mul_right _ bound)) ?_
  exact le_congr (by ipra_pow_eq) (by ipra_pow_eq)
    (Common.mul_le_mul (pw_le_pw (k*f) size) (pw_le_pw_exp hb room))

#print axioms coordinate_size
#print axioms coordinate_price

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
