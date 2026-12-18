import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearAddition

/-! # A factorization of shears at an intersection of subspaces -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N a s b t A U V X Y Z : PTm n}

/-- The first a coordinates form the intersection of the first b
coordinates and their image by A. The first two equations exhibit
the inclusions. The third expresses the quotient map as the sum of
a map killing the first subspace and one killing the second. -/
def prefixMeet (p N a s b t A U V Y Z : PTm n) :=
  mul p N b a (headIn p b t) U ≐ headIn p a s ⋏
  mul p N b a (mul p N N b A (headIn p b t)) V ≐ headIn p a s ⋏
  mul p s N N (tailOut p a s) A ≐
    add p s N (mul p s t N Y (mul p t N N (tailOut p b t) A)) (mul p s t N Z (tailOut p b t))

ipra_subst prefixMeet [subst_mul,subst_add,subst_headIn,subst_tailOut]

theorem meet_fixed (L : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hb : Γ ⊢[PRAAx] N ≐ b+t)
    (u : Γ ⊢[PRAAx] mul p N b a (headIn p b t) U ≐ headIn p a s) :
    Γ ⊢[PRAAx] mul p N N a (blockShear p N b t L) (headIn p a s) ≐ headIn p a s := by
  have f := le_trans Common.one_le_two hp
  exact (mul_eq _ _ _ _ (.eqRefl _) u.eqSymm).eqTrans ((mul_assoc _ _ _ _ _ _ _ f).eqSymm.eqTrans
    ((mul_eq _ _ _ _ (blockShear_headIn _ hp hb) (.eqRefl _)).eqTrans u))

theorem meet_shifted (L : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hb : Γ ⊢[PRAAx] N ≐ b+t)
    (h : Γ ⊢[PRAAx] prefixMeet p N a s b t A U V Y Z) :
    Γ ⊢[PRAAx] mul p N b a
      (mul p N N b (mul p N N N (blockShear p N b t L) A) (headIn p b t)) V ≐ headIn p a s := by
  have f := le_trans Common.one_le_two hp
  exact (mul_eq _ _ _ _ (mul_assoc _ _ _ _ _ _ _ f) (.eqRefl _)).eqTrans
    ((mul_assoc _ _ _ _ _ _ _ f).eqTrans ((mul_eq _ _ _ _ (.eqRefl _) h.andE₂.andE₁).eqTrans
      (meet_fixed L hp hb h.andE₁)))

/-- The small shear times A lies in the double coset of A for the large radical. -/
theorem prefixMeet_factor (hp : Γ ⊢[PRAAx] le two p)
    (ha : Γ ⊢[PRAAx] N ≐ a+s) (hb : Γ ⊢[PRAAx] N ≐ b+t)
    (hA : Γ ⊢[PRAAx] lt A (size p N N)) (hx : Γ ⊢[PRAAx] lt X (size p a s))
    (h : Γ ⊢[PRAAx] prefixMeet p N a s b t A U V Y Z) :
    let L := through p b a s t U X Y
    let R := through p b a s t V X Z
    Γ ⊢[PRAAx] mul p N N N (blockShear p N a s X) A ≐
      mul p N N N (mul p N N N (blockShear p N b t L) A) (blockShear p N b t R) := by
  have f := le_trans Common.one_le_two hp
  have l := through_lt b a s t U X Y f
  have r := through_lt b a s t V X Z f
  refine (blockShear_mul hp ha hx hA).eqTrans (Prf.eqSymm
    ((mul_blockShear hp hb (mul_lt _ _ _ _ _ f) r).eqTrans ?_))
  refine (add_eq _ _ _ (blockShear_mul hp hb l hA)
    (mul_eq _ _ _ _ (mul_through _ _ _ _ f (meet_shifted _ hp hb h)) (.eqRefl _))).eqTrans ?_
  refine (add_assoc _ _ _ _ _ f).eqTrans (add_eq _ _ _ (.eqRefl _) (Prf.eqTrans ?_
    ((mul_eq _ _ _ _ (.eqRefl _) h.andE₂.andE₂).eqTrans (mul_add _ _ _ _ _ _ f)).eqSymm))
  exact add_eq _ _ _ ((mul_eq _ _ _ _ (mul_through _ _ _ _ f h.andE₁) (.eqRefl _)).eqTrans
    (mul_assoc _ _ _ _ _ _ _ f)) (mul_assoc _ _ _ _ _ _ _ f)

#print axioms meet_fixed
#print axioms meet_shifted
#print axioms prefixMeet_factor

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
