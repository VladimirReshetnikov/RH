import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRamifiedIndex
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.EffectiveIndexPositive
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.EffectiveIndexPayment
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.RationalScaleValuation
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.Smooth

/-! # The global multiplier for the ramified source

Count the same source dimension in the selected translates and in the
index product. The scan contains every nontrivial local factor. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' dvd_trans')
open LeanProofs.IPRA.Analysis.RationalScaleValuation (val_power)
open Primes (prime)
open Valuation (val)
open ValuationAdd (le_val_of_dvd)
open SourceIndexEffectiveProduct (effectiveProduct numerator)
open SourceIndexProduct (levelExponent scanProduct scan_product_succ)
open EffectiveIndexPositive (one_le_effective_product one_le_scan)
open EffectiveIndexBound (scaleCost effective_product_le bitBudget_eq)
open EffectiveIndexPayment (indexCharge errorUnit index_charge_pay)

variable {n : ℕ} {Γ : List (Fm PTm n)} (I : Index n) (f s : PTm n)

def multiplier := effectiveProduct I.level I.cutoff I.disc I.modulus I.steps f I.a I.b s

theorem positive (h : Γ ⊢[PRAAx] le one I.level) : Γ ⊢[PRAAx] le one (multiplier I f s) :=
  one_le_effective_product _ _ _ _ _ _ _ _ h

/-- A prime outside the scan contributes zero, including at the upper endpoint. -/
theorem allowance_le {p : PTm n} (h : Γ ⊢[PRAAx] le one I.level) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] le (allowance I p f s) (val p (multiplier I f s)) := by
  ipra_cases lt_or_le p (succ I.level + I.cutoff) as [inside, outside] with [h,hp]
  · let X := I.cutoff
    let N := I.level
    let U := numerator f I.a I.b s
    let E := levelExponent I.steps f I.b s
    let scan := scanProduct N X I.disc I.modulus I.steps U E
    have small := Common.pos_of_one_le (one_le_scan X I.disc I.modulus I.steps U E (succ p) h)
    have factor := Common.pos_of_one_le
      (pw_one_le (le_trans Common.one_le_two hp.andE₁) (allowance I p f s))
    refine le_val_of_dvd hp.andE₁ (Common.pos_of_one_le (positive I f s h))
      (dvd_trans' factor small ?_ (Smooth.prod_prefix_dvd _ _ small inside))
    exact dvd_of_eq' factor (w := scan p)
      ((scan_product_succ N X I.disc I.modulus I.steps U E p).eqTrans (mul_comm _ _))
  · have ne := Order.ne_symm (Common.ne_of_lt (a := I.level) (le_trans (le_add_right _ _) outside))
    have off := EffectiveIndexSupport.exceptional_zero_of_cutoff_le I.disc I.modulus I.steps
      (le_trans (le_add_left _ _) outside)
    have ordinary := allowance_ordinary I f s ne
      (.impI (succ_ne_zero' _ (a := zero) (Prf.hyp0.eqSymm.eqTrans off.wk)))
    exact le_congr ordinary.eqSymm (.eqRefl _) (zero_le _)

/-- The same integer works for the cost estimates at every prime. -/
theorem translated_cost {p j c : PTm n} (h : Γ ⊢[PRAAx] le one I.level)
    (hp : Γ ⊢[PRAAx] prime p) (bound : Γ ⊢[PRAAx] le c (j * allowance I p f s)) :
    Γ ⊢[PRAAx] le c (val p (pw (multiplier I f s) j)) :=
  le_trans bound (le_congr (.eqRefl _) (val_power p _ j hp (positive I f s h)).eqSymm
    (mul_le_mul_left j (allowance_le I f s h hp)))

/-- The exact bit cost per dimension, without a ratio between two
different source dimensions. -/
def rate := f * scaleCost I.level I.cutoff I.steps I.a I.b

theorem multiplier_bound (j A B D Z Dc Zn : PTm n)
    (unit : Γ ⊢[PRAAx] le (rate I f * Dc) (Zn * errorUnit A B D Z)) :
    Γ ⊢[PRAAx] le (pw (pw (multiplier I f s) j) Dc)
      (pw two (Zn * indexCharge j s A B D Z)) := by
  have h : Γ ⊢[PRAAx] le (multiplier I f s) (pw two (rate I f * s)) :=
    le_congr (.eqRefl _) (congrAp2 powF (bitBudget_eq _ _ _ _ _ _ _) (.eqRefl _))
      (effective_product_le _ _ _ _ _ _ _ _ _)
  have hj := le_congr (.eqRefl _) (pw_pow two _ j) (pw_le_pw j h)
  refine le_trans (le_congr (.eqRefl _) (pw_pow two _ Dc) (pw_le_pw Dc hj))
    (pw_le_pw_exp Common.one_le_two ?_)
  unfold indexCharge
  ipra_le 𝔞 j * 𝔞 s * sl unit

theorem paid (j v A B D Z Dc Zn : PTm n)
    (count : Γ ⊢[PRAAx] le (j*s*D) (num 3*v*B))
    (unit : Γ ⊢[PRAAx] le (rate I f * Dc) (Zn * errorUnit A B D Z)) :
    Γ ⊢[PRAAx] le (pw (pw (multiplier I f s) j) Dc)
      (pw two (Zn * (num 3*v*((A * pw B (num 4)) * Z)))) :=
  le_trans (multiplier_bound I f s j A B D Z Dc Zn unit)
    (pw_le_pw_exp Common.one_le_two (mul_le_mul_left Zn (index_charge_pay j s v A B D Z count)))

#print axioms paid
#print axioms allowance_le
#print axioms translated_cost

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
