import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.ReciprocalSquareProduct
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.ReciprocalSquareCutoff
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.ProdLemmas
import IPRADerivations.Core.SumTactics

/-! # A product bound with a cutoff for small bases

At p = i+2 the comparison factor is p/(p−1) before the cutoff
and p²/(p²−1) thereafter. Their product is at most x+2. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.ReciprocalSquareProduct

open_ipra
open LeanProofs.IPRA.SumTactics (inst2_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def envelope : PTm 2 := top * extra
def divisor : PTm 2 := bottom * primeBase

theorem envelope_bound (N x : PTm n) : Γ ⊢[PRAAx]
    le (ap2 (prodF envelope) N x) (succ (succ x) * ap2 (prodF divisor) N x) := by
  unfold envelope divisor
  ipra_rw [prod_mul_body top extra,prod_mul_body bottom primeBase]
  have a := bound (Γ := Γ) N x
  have b := extra_bound (Γ := Γ) N x
  ipra_le 𝔞 (ap2 (prodF extra) N x) * sl a + 𝔞 (ap2 (prodF bottom) N x) * sl b

theorem divisor_pos (i x : PTm n) : Γ ⊢[PRAAx] le one (inst2 divisor i x) := by
  rw [divisor,inst2_mul]
  ipra_rw [bottom_at,primeBase_at i x]
  exact Common.one_le_mul _ _
    (Common.one_le_mul _ _ (Common.one_le_succ _) (Common.one_le_succ _)) (Common.one_le_succ _)

theorem envelope_ge (i x : PTm n) : Γ ⊢[PRAAx] le (inst2 divisor i x) (inst2 envelope i x) := by
  rw [divisor,envelope,inst2_mul bottom primeBase,inst2_mul top extra]
  exact Common.mul_le_mul (ordered i x) (extra_ge i x)

theorem row_bound {i x j : PTm n} (base : Γ ⊢[PRAAx] le i j)
    (big : Γ ⊢[PRAAx] le x i ⟶ le (succ (succ i) * succ (succ i)) (succ (succ j))) :
    Γ ⊢[PRAAx] le (succ (succ j) * inst2 divisor i x) (succ j * inst2 envelope i x) := by
  rw [divisor,envelope,inst2_mul bottom primeBase,inst2_mul top extra]
  ipra_rw [bottom_at,primeBase_at i x,top_at]
  ipra_rcases lt_or_le i x as small | large with [base,big]
  · ipra_rw [extra_small small]
    ipra_le 𝔞 (succ (succ i) * succ (succ (succ i))) * sl base
  · ipra_rw [extra_large large]
    ipra_le 𝔞 (succ (succ i)) * sl (big.impE large)

#print axioms envelope_bound
#print axioms divisor_pos
#print axioms envelope_ge
#print axioms row_bound

end LeanProofs.IPRA.Analysis.ReciprocalSquareProduct
