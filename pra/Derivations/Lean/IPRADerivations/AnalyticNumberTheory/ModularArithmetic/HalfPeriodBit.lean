import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.DyadicGenerator
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OffsetOrder
import IPRADerivations.Core.OrderCertificates

/-! # Complementary indicators on the two halves of a period

If U divides y+1 but 2U does not, its residue modulo 2U is U.
Multiplication by an odd number preserves this residue. Thus the
map τ ↦ −τ y sends each odd label into the opposite half of the
period, even if the map is computed modulo a multiple of 2U. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.HalfPeriodBit

open_ipra
open DyadicGenerator (rem_two_of_not_dvd)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The upper half includes the midpoint and excludes the next period. -/
def mark (U x : PTm n) := eqb (monus U (rem x (two*U))) zero

ipra_subst mark [rem,subst_ap2]

theorem mark_bit (U x : PTm n) :
    Γ ⊢[PRAAx] (mark U x ≐ zero) ⋎ (mark U x ≐ one) :=
  Common.eqb_zero_or_one _ _

theorem mark_zero {U x : PTm n} (low : Γ ⊢[PRAAx] lt (rem x (two*U)) U) :
    Γ ⊢[PRAAx] mark U x ≐ zero :=
  eqb_of_ne (.impI (le_lt_absurd _ Prf.hyp0 low.wk))

theorem mark_one {U x : PTm n} (high : Γ ⊢[PRAAx] le U (rem x (two*U))) :
    Γ ⊢[PRAAx] mark U x ≐ one :=
  eqb_of_eq high

/-- Translating by half a period interchanges the two halves. -/
theorem mark_flip_of_shift (U τ v : PTm n)
    (hU : Γ ⊢[PRAAx] le one U)
    (shift : Γ ⊢[PRAAx] rem τ (two*U) ≐ rem (v+U) (two*U)) :
    Γ ⊢[PRAAx] mark U τ + mark U v ≐ one := by
  have pos := Common.pos_of_one_le (Common.one_le_two_mul U hU)
  have row := div_mod_at (x := v) pos
  ipra_rcases lt_or_le (rem v (two*U)) U as low | high with [pos,row,shift]
  · have step := (congrAdd row.andE₁ (.eqRefl U)).eqTrans (add_assoc _ _ _)
    have eq := shift.eqTrans (div_mod_unique_at pos step (by ipra_le sl low)).andE₂
    have hi := le_congr (.eqRefl _) eq.eqSymm (le_add_left U _)
    exact (congrAdd (mark_one hi) (mark_zero low)).eqTrans (add_zero _)
  · have small := Order.monus_lt_of_le_of_lt_add (q := U) high (by ipra_le sl row.andE₂)
    have eq := shift.eqTrans (div_mod_unique_at (q := succ (quo v (two*U))) pos
      (by ipra_lc natEq row.andE₁ + natEq (eq_add_of_le high))
      (lt_of_lt_of_le small (by ipra_le 𝔞 U))).andE₂
    have lo := lt_congr eq.eqSymm (.eqRefl _) small
    exact (congrAdd (mark_zero lo) (mark_one high)).eqTrans (zero_add _)

/-- The quotient by U is odd. Scaling its remainder gives the midpoint. -/
theorem half_residue {U x : PTm n}
    (hit : Γ ⊢[PRAAx] dvd U x) (miss : Γ ⊢[PRAAx] neg (dvd (two*U) x)) :
    Γ ⊢[PRAAx] rem x (two*U) ≐ U := by
  have eq : Γ ⊢[PRAAx] rem x (two*U) ≐ rem (quo x U) two*U :=
    (rem_of_eq ((factor_of_dvd hit).eqTrans (mul_comm _ _))).eqTrans
      (Division.rem_scale_right U (quo x U) two)
  have odd := rem_two_of_not_dvd (Γ := Γ) (quo x U)
    (.impI (miss.wk.impE (eq.wk.eqTrans (mul_eq_zero_of_left Prf.hyp0))))
  exact eq.eqTrans ((congrMul odd (.eqRefl _)).eqTrans (one_mul _))

theorem odd_of_unit {D τ : PTm n}
    (even : Γ ⊢[PRAAx] dvd two D) (unit : Γ ⊢[PRAAx] gcd τ D ≐ one) :
    Γ ⊢[PRAAx] rem τ two ≐ one :=
  rem_two_of_not_dvd τ (.impI ((Common.not_dvd_one (le_refl two)).impE
    (dvd_congr unit.wk (gcd_greatest_of_dvd Prf.hyp0 even.wk))))

/-- The congruence v + τ y ≡ 0 reduces to τ ≡ v + U modulo 2U. -/
theorem partner_shift (U D τ y v : PTm n)
    (hU : Γ ⊢[PRAAx] le one U) (div : Γ ⊢[PRAAx] dvd (two*U) D)
    (odd : Γ ⊢[PRAAx] rem τ two ≐ one)
    (hit : Γ ⊢[PRAAx] dvd U (y+one)) (miss : Γ ⊢[PRAAx] neg (dvd (two*U) (y+one)))
    (route : Γ ⊢[PRAAx] dvd D (v+τ*y)) :
    Γ ⊢[PRAAx] rem τ (two*U) ≐ rem (v+U) (two*U) := by
  have mid : Γ ⊢[PRAAx] rem U (two*U) ≐ U :=
    (Division.div_mod_of_lt (Common.pos_of_one_le (Common.one_le_two_mul U hU))
      (by ipra_le sl hU)).andE₂
  have keep : Γ ⊢[PRAAx] rem (τ*U) (two*U) ≐ U :=
    (Division.rem_scale_right U τ two).eqTrans ((congrMul odd (.eqRefl _)).eqTrans (one_mul _))
  have times := Division.rem_mul_congr_all (x := τ) (.eqRefl _)
    ((half_residue hit miss).eqTrans mid.eqSymm)
  have swap : Γ ⊢[PRAAx] τ+(v+τ*y) ≐ v+τ*(y+one) := by ipra_ring
  exact (rem_add_of_dvd τ (dvd_trans_all div route)).eqSymm.eqTrans
    ((rem_of_eq swap).eqTrans (Division.rem_add_congr_all (.eqRefl _)
      (times.eqTrans (keep.eqTrans mid.eqSymm))))

theorem mark_flip (U D τ y v : PTm n)
    (hU : Γ ⊢[PRAAx] le one U) (div : Γ ⊢[PRAAx] dvd (two*U) D)
    (odd : Γ ⊢[PRAAx] rem τ two ≐ one)
    (hit : Γ ⊢[PRAAx] dvd U (y+one)) (miss : Γ ⊢[PRAAx] neg (dvd (two*U) (y+one)))
    (route : Γ ⊢[PRAAx] dvd D (v+τ*y)) :
    Γ ⊢[PRAAx] mark U τ + mark U v ≐ one :=
  mark_flip_of_shift U τ v hU (partner_shift U D τ y v hU div odd hit miss route)

#print axioms subst_mark
#print axioms mark_bit
#print axioms mark_flip_of_shift
#print axioms half_residue
#print axioms odd_of_unit
#print axioms partner_shift
#print axioms mark_flip

end LeanProofs.IPRA.AnalyticNumberTheory.HalfPeriodBit
