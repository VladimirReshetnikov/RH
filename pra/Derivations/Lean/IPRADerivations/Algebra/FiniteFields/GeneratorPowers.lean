import IPRADerivations.Algebra.FiniteFields.Words.Constants
import IPRADerivations.Core.CertificateTactics

/-! A small positive power of a primitive element cannot lie in the prime field.
Use the multiplicative order in the prime field to test this directly on the word. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open WordField

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H g i : PTm n}

/-- The scalar words are exactly the first `p` words. If a power were one of
them, multiplying its exponent by `p-1` would give a positive return. -/
theorem generator_power_nonscalar (h : Γ ⊢[PRAAx] valid p d H)
    (hg : Γ ⊢[PRAAx] generator p d H g) (hi : Γ ⊢[PRAAx] le one i)
    (small : Γ ⊢[PRAAx] lt (i * size p one) (size p d)) :
    Γ ⊢[PRAAx] le p (power p d H g i) := by
  ipra_cases (lt_or_le (power p d H g i) p) as [s,ok] with [h,hg,hi,small]
  · have sub := linear h
    have ha : _ ⊢[PRAAx] member p one (power p d H g i) :=
      .andI (lt_congr (.eqRefl _) (pw_one_eq p).eqSymm s) (power_mem h hg.andE₁ i).andE₂
    have back := (power_mul h hg.andE₁.andE₁ i (size p one)).eqTrans
      ((scalar_power h s _).eqTrans (fermat sub ha))
    have low := minimal _ _ _ _ _ (Common.one_le_mul _ _ hi (size_pos sub)) back
    exact .botE _ (lt_irrefl _ _ (lt_of_lt_of_le small (le_congr hg.andE₂ (.eqRefl _) low)))
  · exact ok

/-- Every generator of a quadratic field has nonscalar square, even in characteristic two. -/
theorem generator_square_nonscalar (h : Γ ⊢[PRAAx] valid p two H)
    (hg : Γ ⊢[PRAAx] generator p two H g) :
    Γ ⊢[PRAAx] le p (mul p two H g g) := by
  have step : Γ ⊢[PRAAx] power p two H g two ≐ mul p two H g g := by
    refine (advance p two H g one).eqTrans ?_
    ipra_rw [at_one h hg.andE₁.andE₁] using [subst_mul]
  refine le_congr (.eqRefl _) step (generator_power_nonscalar h hg le_one_two ?_)
  have deg := (pw_one_eq p).eqSymm.eqTrans (cardinality (linear h))
  have sq := (pw_succ p one).eqSymm.eqTrans (cardinality h)
  ipra_rw [pw_one_eq] at sq
  have a := base h
  ipra_le 𝔞 p * sl a with 2 * natEq deg - natEq sq

#print axioms generator_power_nonscalar
#print axioms generator_square_nonscalar

end LeanProofs.IPRA.Algebra.FiniteFields
