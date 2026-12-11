import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistChoiceSelection
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedCharacterInvolutionColumn

/-! A prime in the fixed involution class satisfies the exact candidate
predicate used by the detector's reciprocal prefix. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionCandidateGuards

open_ipra
open RetainedCharacterInvolutionColumn (ordinary_twist_class)
open TwistChoiceSelection (parameters candidateBit candidate_bit_of_guards)
open LeanProofs.IPRA.AnalyticNumberTheory.Euler (cop_comm gcd_remainder_left)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Any prime in the ordinary class is detected as a candidate, with
arbitrary extra input to the detector. -/
theorem prime_in_class_is_candidate (p data : PTm n)
    (prime : Γ ⊢[PRAAx] Primes.prime p)
    (hc : Γ ⊢[PRAAx] rem p (num 18480) ≐ num 9239) :
    Γ ⊢[PRAAx] candidateBit p (parameters (num 18480) (num 9239) data) ≐ one := by
  let Q : PTm n := num 18480
  let a : PTm n := num 9239
  let b : PTm n := num 8
  have hQ : Γ ⊢[PRAAx] le two Q := by dsimp only [Q]; ipra_le!
  have pos := Common.pos_of_two_le hQ
  have hb : Γ ⊢[PRAAx] b ≐ succ (num 7) := .eqRefl _
  have multiple : Γ ⊢[PRAAx] Q ≐ b*num 2310 := by dsimp only [Q, b]; ipra_ring
  have rm := Division.rem_rem_of_mul (x := p) hb pos multiple
  have div : Γ ⊢[PRAAx] a ≐ b*num 1154+num 7 := by dsimp only [a, b]; ipra_ring
  have last : Γ ⊢[PRAAx] rem a b ≐ num 7 :=
    (LeanProofs.IPRA.div_mod_unique_at hb div (by dsimp only [b]; ipra_le!)).andE₂
  have modEight := rm.eqSymm.eqTrans ((congrAp2 remF hc (.eqRefl b)).eqTrans last)
  have cop := (gcd_remainder_left pos p).eqSymm.eqTrans
    ((LeanProofs.IPRA.DiophantineNumberTheory.QuarticStep.congrGcd hc (.eqRefl Q)).eqTrans (ordinary_twist_class (Γ := Γ)).andE₁)
  exact candidate_bit_of_guards p Q a data prime hc modEight (cop_comm hQ cop)

#print axioms prime_in_class_is_candidate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionCandidateGuards
