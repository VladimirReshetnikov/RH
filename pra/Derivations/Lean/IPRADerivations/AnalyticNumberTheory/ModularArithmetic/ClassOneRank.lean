import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.Totient
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ClassOneCount
import IPRADerivations.Foundations.FilteredPartition
import IPRADerivations.Foundations.IntervalAdditive

/-! The first block of a filtered enumeration of units consists of the
representatives congruent to one. Its rank is the exact class count. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ClassOneCount

open_ipra
open LeanProofs.IPRA.Foundations.BoundedReflection (inst2_sgB)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank keepNonzero keepNonzero_at)
open LeanProofs.IPRA.Foundations.IntervalAdditive (sg_of_le_one)
open LeanProofs.IPRA.Signum (sg)
open ResidueMasks (unitMask)
open Totient (totBody inst2_tot)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Filtering a unit by a bit gives the same weight as multiplying the two masks. -/
theorem unit_bit (Q τ : PTm n) {b : PTm n} (hb : Γ ⊢[PRAAx] le b one) :
    Γ ⊢[PRAAx] sg (inst2 totBody τ Q * sg b) ≐ unitMask Q τ * b := by
  rw [inst2_tot]
  refine (Common.congrSg (congrMul (.eqRefl _) (sg_of_le_one hb))).eqTrans ?_
  exact sg_of_le_one (le_congr (.eqRefl _) (one_mul one)
    (Common.mul_le_mul (Common.eqb_le_one _ _) hb))

theorem class_rank (q Q c : PTm n) (hq : Γ ⊢[PRAAx] le two q) (read : Γ ⊢[PRAAx] Q ≐ c*q)
    (units : Γ ⊢[PRAAx] .all ((rem (var 0) (Syn.shift q) ≐ rem one (Syn.shift q)) ⟶
      gcd (var 0) (Syn.shift Q) ≐ one)) :
    Γ ⊢[PRAAx] rank (keepNonzero totBody rawBody) Q (pairT Q q) ≐ c := by
  refine Prf.eqTrans (sum_congr_bounded _ _ _ _ _ ?_) (count q Q c hq read units)
  ipra_enter [_hi]
  ipra_scope τ _ _ shifting [q, Q]
  rw [inst2_sgB]
  refine (Common.congrSg (keepNonzero_at _ _ _ _ _)).eqTrans ?_
  rw [raw_at]
  exact (unit_bit Q' τ (Common.eqb_le_one _ _)).eqTrans (body_at q' Q' τ).eqSymm

#print axioms unit_bit
#print axioms class_rank

end LeanProofs.IPRA.AnalyticNumberTheory.ClassOneCount
