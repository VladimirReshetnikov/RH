import IPRADerivations.Foundations.SingleIndexSums
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRamifiedMatrix

/-! At stage zero the matrix of unit inputs is the identity.
Read each signed coordinate by the finite delta sum. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedTensor

open_ipra
open SpreadRamifiedArray (unpack)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open LeanProofs.IPRA.Foundations.SingleIndexSums (delta delta_at delta_sum)

theorem initial_at (c z f i x j : PTm n) (hi : Γ ⊢[PRAAx] lt i (c*pw z f)) :
    ZT.toZ Γ (combination.val j (payload c z f zero i x)) =
      ZT.toZ Γ ((delta unpack).val j (pairT i x)) := by
  rw [term_at,term,ZT.toZ_mul,delta_at,ZT.toZ_mul]
  rw [val_congr unpack (.eqRefl i) (initial _ _ _ _),unit_at _ _ _ hi]

theorem initial_sum (c z f i x : PTm n) (hi : Γ ⊢[PRAAx] lt i (c*pw z f)) :
    Γ ⊢[PRAAx] ZT.eq (partialSum c z f zero i x (c*pw z f)) (unpack.val i (stage c z f x zero)) := by
  apply ZT.derive
  rw [val_congr unpack (.eqRefl i) (initial _ _ _ _),← delta_sum unpack _ _ _ hi]
  apply ZB.toZ_sum_congr
  ipra_enter [_hj] with [hi] using [subst_payload]
  exact ZT.derive (initial_at _ _ _ _ _ _ hi)

#print axioms initial_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedTensor
