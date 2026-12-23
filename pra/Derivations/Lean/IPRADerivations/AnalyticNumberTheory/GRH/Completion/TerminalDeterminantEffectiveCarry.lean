import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantThreshold
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCofinalCharges
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexReadback

/-! # The binary index request fits the projected cap at nine times the dimension

The comparison with the squared logarithm costs a factor of nine.
Apply the existing estimate at twice the dimension to retain the
factor of two in the denominator of the carry cap. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open Primes (prime)
open SourceIndexArithmetic (supportBit)
open SourceIndexEffectiveProduct (numerator)
open SourceIndexProduct (levelExponent)
open TerminalGainCofinalSource (data)
open TerminalGainPrice (at_variable)
open TerminalIndexEffective (covered exponentAt request)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalSourceGain (scale)

variable {Γ : List (Fm PTm 1)}

private theorem double_exponent {n : ℕ} {Δ : List (Fm PTm n)}
    (a p N P q L f x b d : PTm n) (hp : Δ ⊢[PRAAx] prime p) :
    Δ ⊢[PRAAx] le (two*exponentAt a p N P q L f x b d)
      (exponentAt a p N P q L f x b (two*d)) := by
  have pos := Common.pos_of_one_le (le_trans Common.one_le_two hp.andE₁)
  have bound : Δ ⊢[PRAAx] le (two*quo (numerator f x b d) p) (quo (numerator f x b (two*d)) p) := by
    apply Division.le_quo_of_mul_le pos
    have lower := Division.mul_quo_le (x := numerator f x b d) pos
    unfold numerator at lower ⊢
    ipra_le 𝔞 two*sl lower
  unfold exponentAt SourceIndexProduct.exponent levelExponent
  ipra_le 𝔞 (supportBit p P N a q L*monus one (eqb p P))*sl bound

/-- A copies and T translates are charged after the local quotient is taken. -/
theorem effective_carry (z : SourceData) (p d A T : PTm 1)
    (hp : Γ ⊢[PRAAx] prime p)
    (ready : Γ ⊢[PRAAx] TerminalCofinalCharges.conjunction z d d) :
    Γ ⊢[PRAAx] le (request z A T d p (var 0)) (carryCap z p (A*T*(num 9*d))) := by
  dsimp only [TerminalCofinalCharges.conjunction] at ready
  ipra_rcases ready as ⟨digits,_,high,hL,hd⟩
  have pay := covered z.twist p z.far z.exceptionPrime z.modulus z.lifts z.placeCount
    (z.near*z.base) z.base z.baseLogNum z.baseLogDen (two*d) d digits (le_refl _) hp high hL
  have dbl := double_exponent z.twist p z.far z.exceptionPrime z.modulus z.lifts z.placeCount
    (z.near*z.base) z.base d hp
  unfold carryCap
  apply Division.le_quo_of_mul_le (Common.pos_of_one_le (Common.one_le_two_mul _ hd))
  simp only [request,z.loss_at,at_variable]
  unfold scale
  ipra_le 𝔞 (A*T)*(sl pay + 𝔞 (TerminalOriginalPrimeLoss.denominator z.far z.baseLogDen)*sl dbl)

theorem cofinal_effective_carry (s : Inputs) (x t B P p d A T : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Γ ⊢[PRAAx] le one B)
    (high : Γ ⊢[PRAAx] le (data s x t B P).far P) (hp : Γ ⊢[PRAAx] prime p) :
    let z := data s x t B P
    Γ ⊢[PRAAx] le (request z A T d p (var 0)) (carryCap z p (A*T*(num 9*d))) :=
  effective_carry (data s x t B P) p d A T hp
    (TerminalCofinalCharges.of_guards s x t B P d d srcF srcG large hB high (by ipra_le!))

#print axioms effective_carry
#print axioms cofinal_effective_carry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
