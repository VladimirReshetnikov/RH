import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountHorner
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountRadius

/-! A single coefficient comparison pays for every conjugate at any observation precision. The radius 2ᵖ/4ʲ has signed logarithmic price p − j. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono)
open TerminalGeneratorMultiplier (caps)
open TerminalRateBudget (scale raw)
open TerminalRateCeiling (top bottom paid fits under)
open TerminalRateProduct (change_scale)
open GaussianRationalVariableHornerBudget (denominator_positive)
open TerminalLatticeSample (height get pool)
open TerminalRateProduct (product)
open EffectiveIndexLogarithm (log_le_of_le_two_pow)

variable {Γ : List (Fm PTm 1)}

structure Exponents where
  growth : PTm 1
  decay : PTm 1

namespace Exponents

def price (e : Exponents) (D : PTm 1) :=
  ZT.ofNat (D*e.growth) + (-ZT.ofNat (D*e.decay))

def within (e : Exponents) (F m L i : PTm 1) :=
  let H := address L i
  le (height F H m*pw (num 4) e.decay) (pw two e.growth*divisor H m)

end Exponents

theorem library_price (F m L u i D k : PTm 1) (e : Exponents)
    (hm : Γ ⊢[PRAAx] le one m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (hd : Γ ⊢[PRAAx] le one D) (fit : Γ ⊢[PRAAx] e.within F m L i) :
    let a := raw k (e.price D)
    Γ ⊢[PRAAx] caps (get (pool F m L u) i) m (top (scale D k) a) (bottom (scale D k) a) := by
  intro a
  let X := pw two e.growth
  have hx : Γ ⊢[PRAAx] le one X := pw_one_le Common.one_le_two _
  have init : Γ ⊢[PRAAx] under X one one (ZT.ofNat e.growth*ZT.ofNat one) :=
    .andI (.andI hx (le_refl _)) (log_le_of_le_two_pow _ _ hx (le_refl _))
  have cost : Γ ⊢[PRAAx] under X one D (ZT.ofNat (D*e.growth)) := by
    refine change_scale (le_refl one) hd init ?_
    apply ZT.derive
    ipra_simps
    ring
  have h := product hd cost (reciprocal_power D e.decay hd)
  refine caps_of_log _ _ _ _ _ _ _ hd h
    (caps_mono _ _ _ _ _ _ (denominator_positive _) h.andE₁.andE₂ ?_ (library_caps F m L u i hm rank))
  have four : Γ ⊢[PRAAx] pw (one+one) two ≐ num 4 := by
    ipra_rw [pw_succ (one+one) one,pw_one]
    ipra_ring
  ipra_rw [pw_base_one,← pw_pow (one+one) two e.decay,four,one_mul,Common.mul_one_right X]
  exact fit

#print axioms library_price

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount
