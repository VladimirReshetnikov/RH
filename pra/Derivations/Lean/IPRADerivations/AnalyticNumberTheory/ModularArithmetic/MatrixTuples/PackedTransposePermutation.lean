import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalRetraction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedIntertwinerCount

/-! # Transposition as a permutation of packed rectangle codes -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds)
open LeanProofs.IPRA.Analysis.RationalPermutationSum (permutes of_embeddings)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m d i : PTm n}

theorem writeTranspose_pair (hp : Γ ⊢[PRAAx] le one p) (hi : Γ ⊢[PRAAx] lt i (size p m d)) :
    Γ ⊢[PRAAx] lt (inst2 writeTranspose i (shape p m d)) (size p m d) ⋏
      inst2 readTranspose (inst2 writeTranspose i (shape p m d)) (shape p m d) ≐ i := by
  have e := writeTranspose_at (Γ := Γ) p m d i
  refine .andI (lt_congr e.eqSymm (transpose_size _ _ _) (transpose_lt _ _ _ hp)) ?_
  exact (congrInst2 _ e (.eqRefl _)).eqTrans
    ((readTranspose_at _ _ _ _).eqTrans (transpose_transpose hp hi))

theorem transpose_permutes (m d : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] permutes writeTranspose readTranspose (size p m d) (shape p m d) := by
  refine of_embeddings ?_ (transpose_permutation _ _ hp)
  unfold embeds
  ipra_enter [hi] with [hp] using [subst_size,subst_shape,subst_inst2]
  exact writeTranspose_pair hp hi

#print axioms writeTranspose_pair
#print axioms transpose_permutes

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
