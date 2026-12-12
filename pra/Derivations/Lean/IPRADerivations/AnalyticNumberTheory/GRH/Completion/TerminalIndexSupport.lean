import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexEffective

/-! On the exact support of the source index product a non-level
prime is a small nonsplit prime for the arithmetic loss program. -/

set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexEffective

open_ipra exports
open EffectiveIndexSupport (exceptional exceptional_zero_of_cutoff_le exceptional_le_one
  support_at_level support_off_level exponent_at_level exponent_off_level)
open Primes (prime)
open QuarticTaylorBudgets (strictBinaryLength)
open SourceIndexArithmetic (supportBit)
open SourceIndexEffectiveProduct (numerator)
open SourceIndexProduct (exponent levelExponent)
open TerminalOriginalPrimeLoss (denominator smallNonsplit liftMultiplier)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem nonsplit (p N d q m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hit : Γ ⊢[PRAAx] le one (exceptional p N d q m)) :
    Γ ⊢[PRAAx] lt p N ⋏ (smallNonsplit d p N ≐ one) := by
  have low : Γ ⊢[PRAAx] lt p N := by
    ipra_rcases lt_or_le p N as below | late with *
    · exact below
    · have z := exceptional_zero_of_cutoff_le d q m late
      exact le_lt_absurd _ (le_congr (.eqRefl _) z hit) (le_refl one)
  have neg : Γ ⊢[PRAAx] le one (inst2 quadM p d) :=
    OrderTactics.one_le_of_mul_right (OrderTactics.one_le_of_mul_left (OrderTactics.one_le_of_mul_left
      (OrderTactics.one_le_of_mul_left (OrderTactics.one_le_of_mul_left hit))))
  have sum : Γ ⊢[PRAAx] le (inst2 quadP p d+inst2 quadM p d) one :=
    le_congr (qc_quad_split p d).eqSymm (.eqRefl _) (Common.eqb_le_one _ _)
  have zeroP : Γ ⊢[PRAAx] inst2 quadP p d ≐ zero := by
    apply le_antisymm
    · ipra_le sl neg + sl sum
    · exact zero_le _
  refine .andI low ?_
  unfold smallNonsplit
  ipra_rw [Valuation.isP_of_prime hp,Common.sg_of_one_le (Common.one_le_monus_of_lt p N low),
    zeroP,monus_zero]
  ipra_ring

private theorem boost (m p : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] le one (liftMultiplier m p) := by
  suffices ∀ a : PTm n, Γ ⊢[PRAAx] le one (a*m+monus one a) from this _
  intro a
  ipra_rcases zero_or_succ a as off | active with *
  · ipra_rw [off,monus_zero]
    ipra_le!
  · exact le_trans (Common.one_le_mul _ _ (Order.zero_lt_of_eq_succ active) hm) (le_add_right _ _)

def exponentAt (d p N Q q m f a b h : PTm n) :=
  supportBit p Q N d q m*exponent p Q (numerator f a b h) (levelExponent m f b h)

theorem covered (d p N Q q m f a b L F h k : PTm n)
    (digits : Γ ⊢[PRAAx] le (strictBinaryLength b*F) (num 3*L))
    (width : Γ ⊢[PRAAx] le h (two*k)) (hp : Γ ⊢[PRAAx] prime p)
    (high : Γ ⊢[PRAAx] le N Q) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] le (denominator N F*exponentAt d p N Q q m f a b h)
      (num 9*k*TerminalOriginalPrimeLoss.numerator d p N Q m f a b L F) := by
  unfold exponentAt
  ipra_rcases eq_or_ne p Q as hit | miss with *
  · ipra_rw [support_at_level N d q m (eqb_of_eq hit),exponent_at_level _ _ (eqb_of_eq hit),one_mul]
    ipra_rw [hit] using [TerminalOriginalPrimeExponent.SourceData.subst_numerator]
    exact level d N Q m f a b L F h k width high
  ipra_rw [support_off_level N d q m (eqb_of_ne miss),exponent_off_level _ _ (eqb_of_ne miss)]
  ipra_rcases zero_or_succ (exceptional p N d q m) as no | yes with *
  · ipra_rw [no]
    ipra_le!
  · have good := nonsplit p N d q m hp (Order.zero_lt_of_eq_succ yes)
    have e := ordinary d p N Q m f a b L F h k digits width (le_trans Common.one_le_two hp.andE₁)
      (le_of_lt good.andE₁) good.andE₂ (boost m p hm)
    exact le_trans (mul_le_mul_left _ (le_congr (.eqRefl _) (one_mul _)
      (mul_le_mul_right _ (exceptional_le_one p N d q m)))) e

#print axioms nonsplit
#print axioms covered

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexEffective
