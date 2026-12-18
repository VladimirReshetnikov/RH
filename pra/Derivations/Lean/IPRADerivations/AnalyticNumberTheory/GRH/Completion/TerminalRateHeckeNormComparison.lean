import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalHarmonicCeilingBand
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmStep
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeNormInputs

/-! # Compare the two squared norms directly

The prescribed precision is twice the scale plus one. This costs
at most two units in each direction. A comparison with a power
of adjacent integers suffices for a negative logarithmic price.
One can also compare with the exponential ceiling at any price,
including a positive one. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Analysis.RationalLogarithmRate
  (top bottom under harmonic_ceiling_pair rate_order under_step_power)

variable {Γ : List (Fm PTm 1)} {A B C D T f J a k : PTm 1}

def normPrice (T f J : PTm 1) := ZT.ofNat (num 8*f*T)-ZT.ofNat (J+num 4)

theorem norm_of_ratio (ht : Γ ⊢[PRAAx] le one T)
    (ha : Γ ⊢[PRAAx] le one A) (hb : Γ ⊢[PRAAx] le one B)
    (hc : Γ ⊢[PRAAx] le one C) (hd : Γ ⊢[PRAAx] le one D)
    (cap : Γ ⊢[PRAAx] under (A*D) (B*C) T (normPrice T f J)) :
    Γ ⊢[PRAAx] normTest A B C D T f J (succ (two*T)) := by
  have room : Γ ⊢[PRAAx] le (two*T+succ (two*T)) (two*succ (two*T)) := by ipra_le!
  have price := harmonic_ceiling_pair ht (Common.one_le_succ _) room ha hb hc hd cap
  refine .andI ha (.andI hb (.andI hc (.andI hd ?_)))
  unfold normPrice at price
  ipra_zle zsl price

theorem norm_of_ceiling (ht : Γ ⊢[PRAAx] le one T)
    (ha : Γ ⊢[PRAAx] le one A) (hb : Γ ⊢[PRAAx] le one B)
    (hc : Γ ⊢[PRAAx] le one C) (hd : Γ ⊢[PRAAx] le one D)
    (test : let w := normPrice T f J-ZT.ofNat one
      Γ ⊢[PRAAx] le (A*D*bottom T w) (B*C*top T w)) :
    Γ ⊢[PRAAx] normTest A B C D T f J (succ (two*T)) := by
  let w := normPrice T f J-ZT.ofNat one
  have src := Prf.andI (Common.one_le_mul _ _ ha hd) (Common.one_le_mul _ _ hb hc)
  have cap : Γ ⊢[PRAAx] under (A*D) (B*C) T (w+ZT.ofNat one) :=
    .andI src (rate_order _ _ _ w ht src test)
  exact norm_of_ratio ht ha hb hc hd
    (LeanProofs.IPRA.Analysis.RationalLogarithmRate.under_weaken ht cap (by unfold w; ipra_zle 0))

theorem norm_of_step (ht : Γ ⊢[PRAAx] le one T)
    (ha : Γ ⊢[PRAAx] le one A) (hb : Γ ⊢[PRAAx] le one B)
    (hc : Γ ⊢[PRAAx] le one C) (hd : Γ ⊢[PRAAx] le one D)
    (base : Γ ⊢[PRAAx] le one a)
    (ratio : Γ ⊢[PRAAx] le (A*D*pw (succ a) k) (B*C*pw a k))
    (room : Γ ⊢[PRAAx] le ((J+num 4)*succ a) (num 8*f*T*succ a+k*T)) :
    Γ ⊢[PRAAx] normTest A B C D T f J (succ (two*T)) := by
  refine norm_of_ratio ht ha hb hc hd (under_step_power base ht
    (Common.one_le_mul _ _ ha hd) (Common.one_le_mul _ _ hb hc) ratio ?_)
  unfold normPrice
  ipra_zle sl room

def normExponent (T f J : PTm 1) := two*monus (J+num 4) (num 8*f*T)

theorem norm_of_power (ht : Γ ⊢[PRAAx] le one T)
    (ha : Γ ⊢[PRAAx] le one A) (hb : Γ ⊢[PRAAx] le one B)
    (hc : Γ ⊢[PRAAx] le one C) (hd : Γ ⊢[PRAAx] le one D)
    (test : let e := normExponent T f J
      Γ ⊢[PRAAx] le (A*D*pw (two*T) e) (B*C*pw (pred (two*T)) e)) :
    Γ ⊢[PRAAx] normTest A B C D T f J (succ (two*T)) := by
  have h : Γ ⊢[PRAAx] le two (two*T) := by ipra_le! with [ht]
  have eq := Common.pos_of_two_le h
  have base := Common.le_of_lt_succ (le_congr (.eqRefl _) eq h)
  have ratio := le_congr (congrMul (.eqRefl (A*D)) (congrAp2 powF
    (.eqRefl (normExponent T f J)) eq)) (.eqRefl _) test
  refine norm_of_step ht ha hb hc hd base ratio ?_
  ipra_rw [eq.eqSymm]
  unfold normExponent
  ipra_le 𝔞 (two*T)*sl (Common.le_add_monus (J+num 4) (num 8*f*T))

#print axioms norm_of_ratio
#print axioms norm_of_ceiling
#print axioms norm_of_step
#print axioms norm_of_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
