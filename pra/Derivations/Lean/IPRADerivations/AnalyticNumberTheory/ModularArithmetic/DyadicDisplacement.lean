import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.FirstDivisiblePower
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ResidueDifference
import IPRADerivations.Foundations.BackwardViability

/-! # Moving a nonzero dyadic residue to the half-period

Double until the first vanishing residue. One step earlier the
product is the half-period times an odd number. The search is
bounded by any exponent t for which the period divides 2^t. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.CyclicFrequency

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_mul)
open LeanProofs.IPRA.Foundations.BackwardViability (bit_of_lt_two)

variable {n : ℕ} {Γ : List (Fm PTm n)} {h i t : PTm n}

def displacement (h i t : PTm n) :=
  pw two (pred (firstDivisiblePower two (h+h) i t))

ipra_subst displacement [pw,two,subst_firstDivisiblePower]

theorem odd_half {w : PTm n} (hh : Γ ⊢[PRAAx] le one h)
    (odd : Γ ⊢[PRAAx] neg (dvd two w)) :
    Γ ⊢[PRAAx] rem (h*w) (h+h) ≐ h := by
  have pos := Common.pos_of_one_le (le_trans hh (le_add_right h h))
  have bit : Γ ⊢[PRAAx] rem w two ≐ one := by
    refine .orE (bit_of_lt_two (div_mod_at (x := w) Common.two_pos).andE₂) ?_ .hyp0
    exact .botE _ (odd.wk.impE .hyp0)
  have split := (div_mod_at (x := w) Common.two_pos).andE₁.eqTrans (congrAdd (.eqRefl _) bit)
  have e : Γ ⊢[PRAAx] h*w ≐ (h+h)*quo w two+h :=
    (congrMul (.eqRefl h) split).eqTrans (by ipra_ring)
  have small : Γ ⊢[PRAAx] lt h (h+h) := by ipra_le sl hh
  exact (congrAp2 remF e (.eqRefl _)).eqTrans ((rem_add_mul pos _ _).eqTrans
    (Division.div_mod_of_lt pos small).andE₂)

theorem displacement_spec (hh : Γ ⊢[PRAAx] le one h)
    (hi : Γ ⊢[PRAAx] lt i (h+h)) (ne : Γ ⊢[PRAAx] neg (i ≐ zero))
    (cover : Γ ⊢[PRAAx] dvd (h+h) (pw two t)) :
    Γ ⊢[PRAAx] rem (displacement h i t*i) (h+h) ≐ h := by
  let e := firstDivisiblePower two (h+h) i t
  let w := quo (i*pw two e) (h+h)
  have hm := le_trans hh (le_add_right h h)
  have bound : Γ ⊢[PRAAx] lt i (two*(h+h)) := by ipra_le sl hi + 𝔞 (h+h)
  have q := first_divisible_quotient two (h+h) i t Common.one_le_two hm bound ne cover
  have succE : Γ ⊢[PRAAx] e ≐ succ (pred e) := by
    refine .orE (zero_or_succ e) ?_ .hyp0
    have zeroE : (e ≐ zero) :: Γ ⊢[PRAAx] i*pw two e ≐ i := by
      have he : (e ≐ zero) :: Γ ⊢[PRAAx] e ≐ zero := .hyp0
      ipra_rw [he,pw_zero] using [pw]
      exact Common.mul_one_right _
    have dv := (first_divisible_power two (h+h) i t hm cover).andE₂
    have sm := (Division.div_mod_of_lt (Common.pos_of_one_le hm) hi).andE₂
    exact .botE _ (ne.wk.impE (sm.wk.eqSymm.eqTrans
      ((congrAp2 remF zeroE.eqSymm (.eqRefl _)).eqTrans dv.wk)))
  have eq : Γ ⊢[PRAAx] displacement h i t*i ≐ h*w := by
    refine Common.mul_cancel_eq Common.two_pos ?_
    have p := (congrAp2 powF succE (.eqRefl two)).eqTrans (pw_succ _ _)
    refine Prf.eqTrans ?_ ((congrMul (.eqRefl i) p).eqSymm.eqTrans (q.andE₁.eqTrans ?_))
    · change Γ ⊢[PRAAx] two*(pw two (pred e)*i) ≐ _
      ipra_ring
    · change Γ ⊢[PRAAx] (h+h)*w ≐ _
      ipra_ring
  exact (congrAp2 remF eq (.eqRefl _)).eqTrans (odd_half hh q.andE₂)

#print axioms odd_half
#print axioms displacement_spec

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.CyclicFrequency
