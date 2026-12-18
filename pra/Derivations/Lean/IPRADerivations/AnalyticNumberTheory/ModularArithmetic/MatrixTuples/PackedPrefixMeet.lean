import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearAddition

/-! # A factorization of shears at an intersection of subspaces -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N a s b t A U V X Y Z J D K B : PTm n}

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
    (u : Γ ⊢[PRAAx] mul p N b a (headIn p b t) U ≐ J) :
    Γ ⊢[PRAAx] mul p N N a (blockShear p N b t L) J ≐ J := by
  have f := le_trans Common.one_le_two hp
  exact (mul_eq _ _ _ _ (.eqRefl _) u.eqSymm).eqTrans ((mul_assoc _ _ _ _ _ _ _ f).eqSymm.eqTrans
    ((mul_eq _ _ _ _ (blockShear_headIn _ hp hb) (.eqRefl _)).eqTrans u))

theorem meet_shifted (L : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hb : Γ ⊢[PRAAx] N ≐ b+t)
    (u : Γ ⊢[PRAAx] mul p N b a (headIn p b t) U ≐ J)
    (v : Γ ⊢[PRAAx] mul p N b a (mul p N N b A (headIn p b t)) V ≐ J) :
    Γ ⊢[PRAAx] mul p N b a
      (mul p N N b (mul p N N N (blockShear p N b t L) A) (headIn p b t)) V ≐ J := by
  have f := le_trans Common.one_le_two hp
  exact (mul_eq _ _ _ _ (mul_assoc _ _ _ _ _ _ _ f) (.eqRefl _)).eqTrans
    ((mul_assoc _ _ _ _ _ _ _ f).eqTrans ((mul_eq _ _ _ _ (.eqRefl _) v).eqTrans
      (meet_fixed L hp hb u)))

theorem perturbation_expand (hp : Γ ⊢[PRAAx] le two p)
    (ha : Γ ⊢[PRAAx] N ≐ a+s) (hB : Γ ⊢[PRAAx] lt B (size p N N))
    (hx : Γ ⊢[PRAAx] lt X (size p a s))
    (k : Γ ⊢[PRAAx] mul p N N N K B ≐ A)
    (j : Γ ⊢[PRAAx] mul p N N a K (headIn p a s) ≐ J) :
    Γ ⊢[PRAAx] mul p N N N K (mul p N N N (blockShear p N a s X) B) ≐
      add p N N A (mul p N s N (mul p N a s J X) (mul p s N N (tailOut p a s) B)) := by
  have f := le_trans Common.one_le_two hp
  refine (mul_eq _ _ _ _ (.eqRefl _) (blockShear_mul hp ha hx hB)).eqTrans
    ((mul_add _ _ _ _ _ _ f).eqTrans (add_eq _ _ _ k ?_))
  exact (mul_assoc _ _ _ _ _ _ _ f).eqSymm.eqTrans (mul_eq _ _ _ _
    ((mul_assoc _ _ _ _ _ _ _ f).eqSymm.eqTrans (mul_eq _ _ _ _ j (.eqRefl _))) (.eqRefl _))

theorem perturbation_split (X : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hb : Γ ⊢[PRAAx] N ≐ b+t) (hA : Γ ⊢[PRAAx] lt A (size p N N))
    (u : Γ ⊢[PRAAx] mul p N b a (headIn p b t) U ≐ J)
    (d : Γ ⊢[PRAAx] D ≐ add p s N (mul p s t N Y (mul p t N N (tailOut p b t) A)) Z) :
    let L := through p b a s t U X Y
    Γ ⊢[PRAAx] add p N N A (mul p N s N (mul p N a s J X) D) ≐
      add p N N (mul p N N N (blockShear p N b t L) A) (mul p N s N (mul p N a s J X) Z) := by
  have f := le_trans Common.one_le_two hp
  have l := through_lt b a s t U X Y f
  refine Prf.eqSymm ((add_eq _ _ _ (blockShear_mul hp hb l hA) (.eqRefl _)).eqTrans ?_)
  refine (add_assoc _ _ _ _ _ f).eqTrans (add_eq _ _ _ (.eqRefl _) (Prf.eqTrans ?_
    ((mul_eq _ _ _ _ (.eqRefl _) d).eqTrans (mul_add _ _ _ _ _ _ f)).eqSymm))
  exact add_eq _ _ _ ((mul_eq _ _ _ _ (mul_through _ _ _ _ f u) (.eqRefl _)).eqTrans
    (mul_assoc _ _ _ _ _ _ _ f)) (.eqRefl _)

/-- A perturbation with image in the intersection and row space in the sum of
the two annihilators lies in the same double coset for the large radical. -/
theorem split_perturbation (X : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hb : Γ ⊢[PRAAx] N ≐ b+t) (hA : Γ ⊢[PRAAx] lt A (size p N N))
    (u : Γ ⊢[PRAAx] mul p N b a (headIn p b t) U ≐ J)
    (v : Γ ⊢[PRAAx] mul p N b a (mul p N N b A (headIn p b t)) V ≐ J)
    (d : Γ ⊢[PRAAx] D ≐
      add p s N (mul p s t N Y (mul p t N N (tailOut p b t) A)) (mul p s t N Z (tailOut p b t))) :
    let L := through p b a s t U X Y
    let R := through p b a s t V X Z
    Γ ⊢[PRAAx] add p N N A (mul p N s N (mul p N a s J X) D) ≐
      mul p N N N (mul p N N N (blockShear p N b t L) A) (blockShear p N b t R) := by
  have f := le_trans Common.one_le_two hp
  have r := through_lt b a s t V X Z f
  refine (perturbation_split _ hp hb hA u d).eqTrans
    (Prf.eqSymm ((mul_blockShear hp hb (mul_lt _ _ _ _ _ f) r).eqTrans (add_eq _ _ _ (.eqRefl _) ?_)))
  exact (mul_eq _ _ _ _ (mul_through _ _ _ _ f (meet_shifted _ hp hb u v)) (.eqRefl _)).eqTrans
    (mul_assoc _ _ _ _ _ _ _ f)

/-- The small shear times A lies in the double coset of A for the large radical. -/
theorem prefixMeet_factor (hp : Γ ⊢[PRAAx] le two p)
    (ha : Γ ⊢[PRAAx] N ≐ a+s) (hb : Γ ⊢[PRAAx] N ≐ b+t)
    (hA : Γ ⊢[PRAAx] lt A (size p N N)) (hx : Γ ⊢[PRAAx] lt X (size p a s))
    (h : Γ ⊢[PRAAx] prefixMeet p N a s b t A U V Y Z) :
    let L := through p b a s t U X Y
    let R := through p b a s t V X Z
    Γ ⊢[PRAAx] mul p N N N (blockShear p N a s X) A ≐
      mul p N N N (mul p N N N (blockShear p N b t L) A) (blockShear p N b t R) := by
  exact (blockShear_mul hp ha hx hA).eqTrans
    (split_perturbation _ hp hb hA h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂)

/-- A change of coordinates K puts the intersection first and B = K⁻¹ A. -/
def meetData (p N a s b t A K B J U V Y Z : PTm n) :=
  mul p N N N K B ≐ A ⋏
  mul p N N a K (headIn p a s) ≐ J ⋏
  mul p N b a (headIn p b t) U ≐ J ⋏
  mul p N b a (mul p N N b A (headIn p b t)) V ≐ J ⋏
  mul p s N N (tailOut p a s) B ≐
    add p s N (mul p s t N Y (mul p t N N (tailOut p b t) A)) (mul p s t N Z (tailOut p b t))

ipra_subst meetData [subst_mul,subst_add,subst_headIn,subst_tailOut]

theorem meetData_factor (hp : Γ ⊢[PRAAx] le two p)
    (ha : Γ ⊢[PRAAx] N ≐ a+s) (hb : Γ ⊢[PRAAx] N ≐ b+t)
    (hA : Γ ⊢[PRAAx] lt A (size p N N)) (hB : Γ ⊢[PRAAx] lt B (size p N N))
    (hx : Γ ⊢[PRAAx] lt X (size p a s)) (h : Γ ⊢[PRAAx] meetData p N a s b t A K B J U V Y Z) :
    let L := through p b a s t U X Y
    let R := through p b a s t V X Z
    Γ ⊢[PRAAx] mul p N N N K (mul p N N N (blockShear p N a s X) B) ≐
      mul p N N N (mul p N N N (blockShear p N b t L) A) (blockShear p N b t R) := by
  exact (perturbation_expand hp ha hB hx h.andE₁ h.andE₂.andE₁).eqTrans
    (split_perturbation _ hp hb hA h.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₂.andE₂)

#print axioms perturbation_expand
#print axioms perturbation_split
#print axioms meetData_factor
#print axioms meet_fixed
#print axioms meet_shifted
#print axioms split_perturbation
#print axioms prefixMeet_factor

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
