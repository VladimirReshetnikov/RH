import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnIntersection

/-! # Recovering a triangular decomposition from full intersection dimension -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open PackedRectangle

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N b t A : PTm n}

theorem nullity_full (hp : Γ ⊢[PRAAx] le two p) (ha : Γ ⊢[PRAAx] lt A (size p t b))
    (h : Γ ⊢[PRAAx] nullity p t b A ≐ b) :
    Γ ⊢[PRAAx] A ≐ zero := by
  have u := le_trans Common.one_le_two hp
  have f : Γ ⊢[PRAAx] kernelFrame p t b b A (kernelBasis p t b A) := by
    have q := (nullity_spec t b A hp).andE₁
    ipra_rw [h] at q using [subst_kernelFrame]
    exact q
  have r := reverse_inverse hp f.andE₁ (frameInverse_spec f.andE₂.andE₁).andE₂
  exact (mul_restore hp r ha).eqSymm.eqTrans ((mul_eq _ _ _ _ f.andE₂.andE₂ (.eqRefl _)).eqTrans
    (zero_mul_matrix _ _ _ _ u))

theorem lowerLeft_zero_triangular (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] N ≐ b+t)
    (ha : Γ ⊢[PRAAx] lt A (size p N N)) (h : Γ ⊢[PRAAx] lowerLeft p N b t A ≐ zero) :
    let L := restrictHead p N b t N A
    let R := PackedRectangle.mul p N N t A (tailIn p b t)
    Γ ⊢[PRAAx] A ≐ triangular p N b t (upperPart p b t b L) (upperPart p b t t R) (lowerPart p b t t R) := by
  have u := le_trans Common.one_le_two hp
  refine (horizontal_eta hp hn ha).eqSymm.eqTrans (horizontal_eq _ _ _ ?_
    (vertical_parts u hn (mul_lt _ _ _ _ _ u)).eqSymm)
  refine (vertical_parts u hn (mul_lt _ _ _ _ _ u)).eqSymm.eqTrans (vertical_eq _ _ _ _ (.eqRefl _) ?_)
  exact (tailOut_mul hp hn (mul_lt _ _ _ _ _ u)).eqSymm.eqTrans
    ((PackedRectangle.mul_assoc _ _ _ _ _ _ _ u).eqSymm.eqTrans h)

#print axioms nullity_full
#print axioms lowerLeft_zero_triangular

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
