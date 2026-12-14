import IPRADerivations.Algebra.FiniteSeries.RescaleFactorPower
import IPRADerivations.Algebra.FiniteSeries.TwistLiftInverse
import IPRADerivations.Algebra.FiniteSeries.TwistQuotientFactor
import IPRADerivations.Algebra.FiniteSeries.CoefficientLift

/-! # A single factor test at the unlifted speed

Starting with an inverse modulo p, iterate the identity the
same number of times as the coefficient lift. The twist quotient
is now itself the dilation of an explicitly computed table. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem twist_quotient_lift (p k F R S d Z g Y m W : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d) (hk : Γ ⊢[PRAAx] le (succ d) k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (fixed : let q := pw p k
      Γ ⊢[PRAAx] jetMul q F R S (succ d) Y (jetUnit q F R S (succ d)) ≐ Y)
    (init : Γ ⊢[PRAAx] entry Y zero ≐ coeffUnit (pw p k) F R S)
    (inv : Γ ⊢[PRAAx] rem (g*m) p ≐ one)
    (act : let q := pw p k
      Γ ⊢[PRAAx] jetRescale q F R S (succ d) Z Y ≐
        jetMul q F R S (succ d) (jetPower q F R S (succ d) Y m) (jetDilation q F (succ d) p W)) :
    let q := pw p k
    let z := coeffLift p k F R S Z
    let H := factorIteration q F R S (succ d) Z m W (pw q k)
    let e := twistExponent p k d g * pred (pw q (succ d))
    Γ ⊢[PRAAx] twistQuotient p k F R S d z g Y ≐
      jetDilation q F (succ d) p (jetPower q F R S (succ d) H e) := by
  intro q z H e
  have kpos := le_trans (Common.one_le_succ d) hk
  have hq := le_trans hp.andE₁ (le_base_pw kpos)
  have inverse := twist_lift_inverse p k d g m hp kpos hd hk inv
  have factor := rescale_factor_power q F R S (succ d) Z p m Y W (pw q k) hq hF hR fixed act
  exact twist_quotient_of_dilation p k F R S d z g Y _ _ H hq hF hR fixed init inverse factor (.eqRefl _)

#print axioms twist_quotient_lift

end LeanProofs.IPRA.Algebra.FiniteSeries
