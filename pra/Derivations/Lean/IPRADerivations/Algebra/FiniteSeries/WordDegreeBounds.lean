import IPRADerivations.Algebra.FiniteSeries.WordDegreeAdd

/-! # Degrees and complementary exponents in a convolution

At an output of degree k, the exponent needed to clear a factor
of degree k−r is the unused amount d−k plus the other degree r. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem word_index_low (d U j i : PTm n)
    (h : Γ ⊢[PRAAx] lt (quo i (wordBlock d U)) j) :
    Γ ⊢[PRAAx] lt i (wordBlock d U * j) :=
  Division.lt_mul_of_quo_lt (word_block_pos d U) h

theorem word_degree_split (d U m i : PTm n)
    (hm : Γ ⊢[PRAAx] lt m (wordLength d U))
    (hi : Γ ⊢[PRAAx] lt i (succ m))
    (left : Γ ⊢[PRAAx] inst2 wordMask i (pairT d U) ≐ zero)
    (right : Γ ⊢[PRAAx] inst2 wordMask (monus m i) (pairT d U) ≐ zero) :
    let B := wordBlock d U
    Γ ⊢[PRAAx] (quo m B ≐ quo i B + quo (monus m i) B) ⋏
      (monus d (quo (monus m i) B) ≐ monus d (quo m B) + quo i B) := by
  intro B
  have addr := eq_add_of_le (Common.le_of_lt_succ hi)
  have parts := (congrAp2 quoF addr (.eqRefl B)).eqTrans
    (word_degree_add _ _ _ _ left right (lt_congr addr (.eqRefl _) hm))
  have budget := eq_add_of_le (word_degree_le _ _ _ hm)
  refine .andI parts ?_
  refine (congrMonus ?_ (.eqRefl _)).eqTrans (add_monus _ _)
  refine budget.eqTrans ((congrAdd parts (.eqRefl _)).eqTrans ?_)
  ipra_ring

#print axioms word_index_low
#print axioms word_degree_split

end LeanProofs.IPRA.Algebra.FiniteSeries
