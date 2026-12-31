import IPRADerivations.Algebra.QuadraticResidueLift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexLevelProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumOrdinary

/-! # Removing the ordinary conductor at the selected level

The conductor divides a power of 2310. The level primes have remainder
one modulo a multiple of 18480. For a numerator with this conductor as
denominator we can thus compute a representative modulo the square
ideal, and the zero test needs only the numerator. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftLaw fraction_lift norm_square)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_mul_right coprime_pow_left)
open PrimeRemainderCenterName (source)
open PrimeRemainderAdmissibleRanks (fieldExponent)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase windowWidth)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open PrincipalLevelComputedNorm (principalProduct)
open PrincipalLevelModulus (progressionModulus)
open PrincipalLevelOrder (piM order_data)
open PrincipalLevelSplitRoot (formConstant)
open SpreadNeighborOrdinaryConductor (conductor)
open TerminalVacuumOrdinary (conductor_dvd)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t : PTm 1)

theorem conductor_coprime (r v M : PTm 1) (left : s.leftModulus = num 18480)
    (hc : Γ ⊢[PRAAx] gcd M (progressionModulus s.leftModulus s.twist x) ≐ one) :
    Γ ⊢[PRAAx] gcd (conductor r v) (M*M) ≐ one := by
  have base : Γ ⊢[PRAAx] dvd (num 2310) s.leftModulus := by
    rw [left]
    exact dvd_of_multiple (k := num 8) (by ipra_ring)
  have hk := Common.one_le_mul (Γ := Γ) two (fieldExponent x+num 6) Common.one_le_two
    (le_trans (Common.one_le_succ (num 5)) (le_add_left _ _))
  have dq := dvd_trans_all (dvd_mul_all s.twist base) (Common.dvd_pw _ hk)
  have small := Gcd.coprime_divisors (Gcd.coprime_symm hc) dq (dvd_refl M)
  have e := coprime_pow_left (coprime_mul_right small small) (r+v+num 3)
  exact Gcd.coprime_divisors e (conductor_dvd r v) (dvd_refl _)

def levelLift (r v : PTm 1) (y : QT 1) :=
  let Q := progressionModulus s.leftModulus s.twist x
  let b := cofinalBase s x t
  let W := windowWidth s x t
  let M := principalProduct s.twist Q b W
  let a := -ZT.ofNat (formConstant s.twist)
  let π := piM s.twist Q b W
  liftLaw a (ZT.ofNat one) (QT.mul a (ZT.ofNat one) π π) y (conductor r v) (M*M)

theorem level_lift (r v : PTm 1) (y : QT 1) (left : s.leftModulus = num 18480)
    (src : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) x)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one))) :
    Γ ⊢[PRAAx] levelLift s x t r v y := by
  have a := level_inputs s x t left src large div
  have h := order_data _ _ _ _ a.andE₁ a.andE₂.andE₁ a.andE₂.andE₂
  dsimp only at h
  ipra_rcases h as ⟨_,_,_,hm,cop,_,_,hn⟩
  exact fraction_lift _ _ _ y _ _ (Common.one_le_mul _ _ hm hm) (norm_square _ _ _ _ hn)
    (conductor_coprime s x r v _ left cop)

theorem level_lift_closed (r v : PTm 1) (y : QT 1) (left : s.leftModulus = num 18480) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 1
      ((source s.leftModulus s.twist ⋏ source s.rightModulus s.twist) ⋏
        le (cutoffWithSupply supplyThreshold s t) x ⋏ dvd s.leftModulus (two*(s.twist+one)) ⟶
          levelLift s x t r v y) :=
  closeUniv 1 (.impI (level_lift s x t r v y left
    Prf.hyp0.andE₁ Prf.hyp0.andE₂.andE₁ Prf.hyp0.andE₂.andE₂))

#print axioms conductor_coprime
#print axioms level_lift
#print axioms level_lift_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
