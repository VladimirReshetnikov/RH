import IPRADerivations.Algebra.FiniteSeries.WordIndicator

/-! # Degree of a contributing pair of packed addresses -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Foundations.KroneckerDegrees

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- If two packed positions hit a stored target, their degrees add
to the target degree. The hit itself supplies the room for digit addition. -/
theorem word_index_hit_degree (d U e f j k l m : PTm n)
    (he : Γ ⊢[PRAAx] word d U e k) (hf : Γ ⊢[PRAAx] word d U f l)
    (hj : Γ ⊢[PRAAx] word d U j m) (hm : Γ ⊢[PRAAx] le m d)
    (hit : Γ ⊢[PRAAx] wordIndex d U e k + wordIndex d U f l ≐ wordIndex d U j m) :
    Γ ⊢[PRAAx] k + l ≐ m := by
  have addr := (word_index_add _ _ _ _ _ _).eqSymm.eqTrans hit
  have room := word_index_room _ _ _ _ (lt_congr addr.eqSymm (.eqRefl _) (word_index_lt _ _ _ _ hj hm))
  exact (word_index_unique _ _ _ _ _ _ (word_add _ _ _ _ _ _ he hf room) hj room hm addr).andE₁

#print axioms word_index_hit_degree

end LeanProofs.IPRA.Algebra.FiniteSeries
