import IPRADerivations.Algebra.FiniteSeries.WordSupport

/-! # Total degree in a packed convolution

The quotient by the block size reads the degree. For valid summands
whose sum survives truncation, addition of the exponent words cannot
carry into the degree block. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Foundations.KroneckerDegrees

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem word_degree_le (d U i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (wordLength d U)) :
    Γ ⊢[PRAAx] le (quo i (wordBlock d U)) d :=
  Common.le_of_lt_succ (Division.quo_lt_of_lt_mul (word_block_pos d U) hi)

theorem word_degree_add (d U i j : PTm n)
    (hi : Γ ⊢[PRAAx] inst2 wordMask i (pairT d U) ≐ zero)
    (hj : Γ ⊢[PRAAx] inst2 wordMask j (pairT d U) ≐ zero)
    (h : Γ ⊢[PRAAx] lt (i+j) (wordLength d U)) :
    Γ ⊢[PRAAx] quo (i+j) (wordBlock d U) ≐ quo i (wordBlock d U) + quo j (wordBlock d U) := by
  let B := wordBlock d U
  have split (z : PTm n) : Γ ⊢[PRAAx] z ≐ wordIndex d U (rem z B) (quo z B) :=
    (div_mod_at (word_block_pos _ _)).andE₁
  have addr := (congrAdd (split i) (split j)).eqTrans (word_index_add _ _ _ _ _ _)
  have room := word_index_room _ _ _ _ (lt_congr addr (.eqRefl _) h)
  have both := word_add _ _ _ _ _ _ (word_of_mask _ _ _ hi) (word_of_mask _ _ _ hj) room
  ipra_rw [addr] using [quo]
  exact (word_index_read _ _ _ _ both room).andE₁

#print axioms word_degree_le
#print axioms word_degree_add

end LeanProofs.IPRA.Algebra.FiniteSeries
