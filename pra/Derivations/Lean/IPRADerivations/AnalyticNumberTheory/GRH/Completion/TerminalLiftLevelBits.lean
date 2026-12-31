import IPRADerivations.Core.Conjunction
import IPRADerivations.Foundations.PowerTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBesselScale
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeFlatSize
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateSelected

/-! # Bit bound for the product of the three level primes

The principal pair costs at most 22 powers of the cofinal base.
The further prime costs at most 25 times the near rank in the
same units. This uses the upper endpoint of the certified window. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftLevel

open_ipra
open FinalLevelPlaceCount (fullCount)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (cofinal_guards cutoffFloor)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase cutoffWithPrincipal field_count_fits windowWidth)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrincipalLevelComputedNorm (principalProduct principal_product_bounds)
open PrincipalLevelModulus (progressionModulus)
open TerminalGainArchCofinal (level)
open TerminalRateHeckeBudget (full_count_twelfth level_product_bits)
open TerminalRateSelected (certified)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t : PTm 1)

def modulus (D : PTm 1) :=
  let M := principalProduct s.twist (progressionModulus s.leftModulus s.twist x)
    (cofinalBase s x t) (windowWidth s x t)
  M * level s x t D

theorem scale_bounds (src : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x) :
    Γ ⊢[PRAAx] le (num 62501) x ⋏ le s.twist x ⋏
      le (fullCount s.leftModulus x) (pw x (num 12)) := by
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x := le_trans (le_add_right _ _) large
  have floor : Γ ⊢[PRAAx] le (cutoffFloor s t) x := le_trans (le_add_right _ _) places
  ipra_rcases cofinal_guards s x t floor as ⟨_,_,_,_,ax,ha,_⟩
  have scale := le_trans (le_base_pw (Common.one_le_succ (num 2499))) ax
  exact ipra_and [le_trans ha scale,
    le_trans (le_add_right _ _) (le_trans (field_count_fits s x t large) scale),
    full_count_twelfth s x t src places]

theorem base_bits (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) :
    Γ ⊢[PRAAx] le (cofinalBase s x t) (pw two x) := by
  let B := cofinalBase s x t
  have up : Γ ⊢[PRAAx] le B (pw B (num 11)) := le_base_pw (Common.one_le_succ _)
  have bits := level_product_bits s x t B B srcF srcG large up up
  exact le_trans (le_congr (.eqRefl _) (Common.pw_two B) (le_base_pw Common.one_le_two)) bits

theorem modulus_bits (B D : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x)
    (cert : Γ ⊢[PRAAx] certified s x t B D) :
    Γ ⊢[PRAAx] le one (modulus s x t D) ⋏ le (modulus s x t D) (pw two (pw x (num 3))) := by
  have pair := cert.andE₁
  have first := (prime_of_test pair.andE₂.andE₁.andE₁).andE₁
  have second := (prime_of_test pair.andE₂.andE₂.andE₁.andE₁).andE₁
  have last := (prime_of_test cert.andE₂.andE₂.andE₁).andE₁
  refine .andI (Common.one_le_mul _ _ (Common.one_le_mul _ _
    (le_trans Common.one_le_two first) (le_trans Common.one_le_two second))
    (le_trans Common.one_le_two last)) ?_
  let e := num 22+num 25*nearRank x
  have hx := (scale_bounds s x t srcF large).andE₁
  have hm := (SpreadBesselScale.ranks x (le_trans (by ipra_le!) hx)).andE₁
  have size : Γ ⊢[PRAAx] le e (num 47*x) := by
    unfold e
    ipra_le 25*sl hm + 22*sl (le_trans (Common.one_le_succ (num 62500)) hx)
  have cap : Γ ⊢[PRAAx] le (num 47) x := le_trans (by ipra_le!) hx
  have room : Γ ⊢[PRAAx] le (x*e) (pw x (num 3)) :=
    le_congr (.eqRefl _) (by ipra_pow_eq)
      (mul_le_mul_left x (le_trans size (mul_le_mul_right x cap)))
  have factors := Common.mul_le_mul (principal_product_bounds _ _ _ _ pair).andE₂
    cert.andE₂.andE₂.andE₂.andE₂
  have bound := base_bits s x t srcF srcG (le_trans (le_add_right _ _) large)
  have up : Γ ⊢[PRAAx] le (modulus s x t D) (pw (cofinalBase s x t) e) :=
    le_congr (.eqRefl _) (pw_add _ _ _).eqSymm factors
  exact le_trans up (le_trans (le_congr (.eqRefl _) (pw_pow _ _ _) (pw_le_pw e bound))
    (pw_le_pw_exp Common.one_le_two room))

#print axioms scale_bounds
#print axioms base_bits
#print axioms modulus_bits

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftLevel
