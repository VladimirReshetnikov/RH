import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiFloorSum
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ResidueLowBit
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.UnitReflection

/-! # Consecutive floor differences from the two carry tests

For opposite nonzero residues A and M−A take the difference of
the indicators for addition without a carry. This is exactly the
increment of the floor difference. When j or j+1 is a multiple of
the modulus the two indicators coincide. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open ModularArithmetic (lowBit subst_lowBit low_bit_complement low_bit_of_dvd
  low_bit_of_dvd_succ quotient_step)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A M j : PTm n}

def signedStep (M A j : PTm n) :=
  ZT.ofNat (lowBit M (monus M A) j) - ZT.ofNat (lowBit M A j)
ipra_subst signedStep [ZT.subst_sub,ZT.subst_ofNat,subst_lowBit]

theorem floor_gap_step (j : PTm n) (ha : Γ ⊢[PRAAx] lt A M) (pos : Γ ⊢[PRAAx] le one A) :
    Γ ⊢[PRAAx] ZT.eq (floorGap M (succ j) A) (floorGap M j A + signedStep M A j) := by
  have hm := le_trans pos (le_of_lt ha)
  have hr := Totatives.monus_lt (Common.pos_of_one_le pos) ha
  ipra_lc [floorGap,signedStep] natEq (quotient_step A j hm) - natEq (quotient_step (monus M A) j hm) +
    natEq (low_bit_complement j ha) - natEq (low_bit_complement j hr)

theorem skip_initial (ha : Γ ⊢[PRAAx] lt A M) (pos : Γ ⊢[PRAAx] le one A)
    (hit : Γ ⊢[PRAAx] dvd M j) :
    Γ ⊢[PRAAx] ZT.eq (signedStep M A j) (ZT.ofNat zero) := by
  have hr := Totatives.monus_lt (Common.pos_of_one_le pos) ha
  ipra_lc [signedStep] natEq (low_bit_of_dvd hr hit) - natEq (low_bit_of_dvd ha hit)

theorem skip_final (ha : Γ ⊢[PRAAx] lt A M) (pos : Γ ⊢[PRAAx] le one A)
    (hit : Γ ⊢[PRAAx] dvd M (succ j)) :
    Γ ⊢[PRAAx] ZT.eq (signedStep M A j) (ZT.ofNat zero) := by
  have hr := Totatives.monus_lt (Common.pos_of_one_le pos) ha
  ipra_lc [signedStep] natEq (low_bit_of_dvd_succ hr (Common.one_le_monus_of_lt _ _ ha) hit) -
    natEq (low_bit_of_dvd_succ ha pos hit)

#print axioms subst_signedStep
#print axioms floor_gap_step
#print axioms skip_initial
#print axioms skip_final

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
