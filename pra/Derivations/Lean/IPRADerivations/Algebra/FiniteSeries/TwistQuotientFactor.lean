import IPRADerivations.Algebra.FiniteSeries.TwistQuotient
import IPRADerivations.Algebra.FiniteSeries.PowerPeriod
import IPRADerivations.Algebra.FiniteSeries.ProductFactors
import IPRADerivations.Algebra.FiniteSeries.JetDilationEvaluation

/-! # The correction factor of a univariate twist

Suppose rescaling Y gives Y^m P. If sm acts as one on Y then the
twisted series is Y P^s. The quotient program raises its denominator
to q^N − 1 and multiplies by Y. The Y factors cancel by the period
of a principal unit. The remaining power of P commutes with dilation. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.DyadicGain (amplitude_absorb)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_twist_of_factor (q F R S N z s Y m P : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (fixed : Γ ⊢[PRAAx] jetMul q F R S N Y (jetUnit q F R S N) ≐ Y)
    (init : Γ ⊢[PRAAx] entry Y zero ≐ coeffUnit q F R S)
    (inv : Γ ⊢[PRAAx] rem (s * m) (pw q N) ≐ one)
    (factor : Γ ⊢[PRAAx] jetRescale q F R S N z Y ≐ jetMul q F R S N (jetPower q F R S N Y m) P) :
    Γ ⊢[PRAAx] jetTwist q F R S N z s Y ≐ jetMul q F R S N Y (jetPower q F R S N P s) := by
  have period := jet_modulus_period q F R S N Y N hq hF hR fixed init (amplitude_absorb N)
  have res := (congrAp2 remF (mul_comm m s) (.eqRefl _)).eqTrans inv
  refine (jet_power_congr _ _ _ _ _ factor (.eqRefl _)).eqTrans ?_
  refine (jet_power_mul _ _ _ _ _ _ _ _ hq hF hR).eqTrans (jet_mul_congr _ _ _ _ _ ?_ (.eqRefl _))
  exact (jet_power_power _ _ _ _ _ _ _ _ hq hF hR).eqTrans
    (jet_power_of_rem_one _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF fixed period res)

/-- Cancel the common factor Y. The formula for the quotient program
holds even if the remaining factor P is an arbitrary raw code. -/
theorem jet_quotient_common_factor (q F R S N Y T P : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (fixed : Γ ⊢[PRAAx] jetMul q F R S N Y (jetUnit q F R S N) ≐ Y)
    (init : Γ ⊢[PRAAx] entry Y zero ≐ coeffUnit q F R S)
    (factor : Γ ⊢[PRAAx] T ≐ jetMul q F R S N Y P) :
    Γ ⊢[PRAAx] jetQuotient q F R S N Y T ≐ jetPower q F R S N P (pred (pw q N)) := by
  have pos := le_trans Common.one_le_two hq
  unfold jetQuotient
  have split := (jet_power_congr _ _ _ _ _ factor (.eqRefl (pred (pw q N)))).eqTrans
    ((jet_power_mul _ _ _ _ _ _ _ _ hq hF hR).eqTrans (jet_mul_comm _ _ _ _ _ _ _ pos hF))
  refine (jet_mul_congr _ _ _ _ _ split (.eqRefl Y)).eqTrans ?_
  refine (jet_mul_assoc _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  refine (jet_mul_congr _ _ _ _ _ (.eqRefl _) (jet_inverse_power_mul _ _ _ _ _ _ hq hF hR fixed init)).eqTrans ?_
  exact (jet_mul_comm _ _ _ _ _ _ _ pos hF).eqTrans (jet_power_unit _ _ _ _ _ _ _ hq hF hR)

theorem twist_quotient_of_factor (p k F R S d z g Y m P : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (fixed : let q := pw p k
      Γ ⊢[PRAAx] jetMul q F R S (succ d) Y (jetUnit q F R S (succ d)) ≐ Y)
    (init : Γ ⊢[PRAAx] entry Y zero ≐ coeffUnit (pw p k) F R S)
    (inv : Γ ⊢[PRAAx] rem (twistExponent p k d g * m) (pw (pw p k) (succ d)) ≐ one)
    (factor : let q := pw p k
      Γ ⊢[PRAAx] jetRescale q F R S (succ d) z Y ≐ jetMul q F R S (succ d) (jetPower q F R S (succ d) Y m) P) :
    let q := pw p k
    Γ ⊢[PRAAx] twistQuotient p k F R S d z g Y ≐
      jetPower q F R S (succ d) P (twistExponent p k d g * pred (pw q (succ d))) := by
  have twist := jet_twist_of_factor _ _ _ _ _ _ _ _ _ _ hq hF hR fixed init inv factor
  exact (jet_quotient_common_factor _ _ _ _ _ _ _ _ hq hF hR fixed init twist).eqTrans
    (jet_power_power _ _ _ _ _ _ _ _ hq hF hR)

theorem twist_quotient_of_dilation (p k F R S d z g Y m P W : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (fixed : let q := pw p k
      Γ ⊢[PRAAx] jetMul q F R S (succ d) Y (jetUnit q F R S (succ d)) ≐ Y)
    (init : Γ ⊢[PRAAx] entry Y zero ≐ coeffUnit (pw p k) F R S)
    (inv : Γ ⊢[PRAAx] rem (twistExponent p k d g * m) (pw (pw p k) (succ d)) ≐ one)
    (factor : let q := pw p k
      Γ ⊢[PRAAx] jetRescale q F R S (succ d) z Y ≐ jetMul q F R S (succ d) (jetPower q F R S (succ d) Y m) P)
    (dilation : Γ ⊢[PRAAx] jetDilation (pw p k) F (succ d) p W ≐ P) :
    let q := pw p k
    let e := twistExponent p k d g * pred (pw q (succ d))
    Γ ⊢[PRAAx] twistQuotient p k F R S d z g Y ≐
      jetDilation q F (succ d) p (jetPower q F R S (succ d) W e) := by
  refine (twist_quotient_of_factor _ _ _ _ _ _ _ _ _ _ _ hq hF hR fixed init inv factor).eqTrans ?_
  exact (jet_power_congr _ _ _ _ _ dilation.eqSymm (.eqRefl _)).eqTrans
    (jet_dilation_power _ _ _ _ _ _ _ _ hq hF hR).eqSymm

#print axioms jet_twist_of_factor
#print axioms jet_quotient_common_factor
#print axioms twist_quotient_of_factor
#print axioms twist_quotient_of_dilation

end LeanProofs.IPRA.Algebra.FiniteSeries
