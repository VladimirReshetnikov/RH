import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountHorner
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountRadius

/-! Compare a single coefficient bound with the actual rational ceiling at every observation precision. The simpler radius 2ᵖ/4ʲ remains sufficient at price p − j. -/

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

def clears (e : Exponents) (F m L i D k : PTm 1) :=
  let H := address L i
  accepts (height F H m) (divisor H m) D k (e.price D)

end Exponents

private theorem growth_decay (e : Exponents) (D k : PTm 1) (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] accepts (pw two e.growth*pw one (two*e.decay))
      (one*pw (one+one) (two*e.decay)) D k (e.price D) := by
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
  exact accepts_of_log _ _ _ _ _ hd h

theorem clears_of_within (e : Exponents) (F m L i D k : PTm 1)
    (hd : Γ ⊢[PRAAx] le one D) (fit : Γ ⊢[PRAAx] e.within F m L i) :
    Γ ⊢[PRAAx] e.clears F m L i D k := by
  let X := pw two e.growth
  have hy := pw_one_le (Γ := Γ) (le_add_right (one : PTm 1) one) (two*e.decay)
  refine accepts_mono _ _ _ _ _ _ _ (Common.one_le_mul _ _ (le_refl one) hy) ?_
    (growth_decay e D k hd)
  have four : Γ ⊢[PRAAx] pw (one+one) two ≐ num 4 := by
    ipra_rw [pw_succ (one+one) one,pw_one]
    ipra_ring
  ipra_rw [pw_base_one,← pw_pow (one+one) two e.decay,four,one_mul,Common.mul_one_right X]
  exact fit

theorem library_of_clears (F m L u i D k : PTm 1) (e : Exponents)
    (hm : Γ ⊢[PRAAx] le one m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (hd : Γ ⊢[PRAAx] le one D) (fit : Γ ⊢[PRAAx] e.clears F m L i D k) :
    let a := raw k (e.price D)
    Γ ⊢[PRAAx] caps (get (pool F m L u) i) m (top (scale D k) a) (bottom (scale D k) a) := by
  intro a
  exact caps_of_radius _ _ _ _ _ _ _ hd (denominator_positive _) fit (library_caps F m L u i hm rank)

theorem library_price (F m L u i D k : PTm 1) (e : Exponents)
    (hm : Γ ⊢[PRAAx] le one m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (hd : Γ ⊢[PRAAx] le one D) (fit : Γ ⊢[PRAAx] e.within F m L i) :
    let a := raw k (e.price D)
    Γ ⊢[PRAAx] caps (get (pool F m L u) i) m (top (scale D k) a) (bottom (scale D k) a) := by
  exact library_of_clears F m L u i D k e hm rank hd (clears_of_within e F m L i D k hd fit)

#print axioms clears_of_within
#print axioms library_of_clears
#print axioms library_price

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount
