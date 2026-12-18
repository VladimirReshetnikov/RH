import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearIndices
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearLine

/-! # A proper cyclic invariant subspace containing the distinguished line -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N q k l t A D Z T K J X Y : PTm n}

/-- An adapted basis with first vector unchanged and companion restriction
to a nonzero proper invariant subspace of dimension k. -/
def properLineBasis (p N k l t A D Z T K J : PTm n) :=
  (N ≐ k+t ⋏ k ≐ one+l ⋏ le one t) ⋏
  (basisChange p N K J ⋏ fixesFirst p N K ⋏ conjugate p N K J A ≐ triangular p N k t D Z T) ⋏
  (lt Z (size p k t) ⋏ lt T (size p t t)) ⋏
  (companion p k D ⋏ frameTest p k k D ≐ one)

ipra_subst properLineBasis [subst_basisChange,subst_fixesFirst,subst_conjugate,subst_triangular,
  subst_size,subst_companion,subst_frameTest]

theorem properLine_width (a : Γ ⊢[PRAAx] properLineBasis p N k l t A D Z T K J)
    (hn : Γ ⊢[PRAAx] N ≐ one+q) : Γ ⊢[PRAAx] q ≐ l+t := by
  have h := shear_width a.andE₁.andE₁ a.andE₁.andE₂.andE₁ (.eqRefl _)
  have e := hn.eqSymm.eqTrans h
  exact succ_inj (((succ_eq_add_one _).eqTrans (IPRA.add_comm _ _)).eqTrans
    (e.eqTrans ((IPRA.add_comm _ _).eqTrans (succ_eq_add_one _).eqSymm)))

theorem properLine_product (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] N ≐ one+q)
    (a : Γ ⊢[PRAAx] properLineBasis p N k l t A D Z T K J)
    (hx : Γ ⊢[PRAAx] lt X (size p one l)) (hy : Γ ⊢[PRAAx] lt Y (size p one t)) :
    let E := mul p k k k D (shear p k l X)
    let W := inst2 splitShearBody (X * size p one t + Y) (splitShearData p N q l t K J)
    Γ ⊢[PRAAx] conjugate p N K J (mul p N N N A (shear p N q W)) ≐
      triangular p N k t E (lineBlock p k l t E Z Y) T := by
  have b := a.andE₂.andE₁
  have r := a.andE₂.andE₂.andE₁
  refine Prf.eqTrans ?_ (transportShear_line hp a.andE₁.andE₁ a.andE₁.andE₂.andE₁
    (properLine_width a hn) r.andE₁ r.andE₂ b.andE₁ b.andE₂.andE₁ b.andE₂.andE₂ hx hy)
  have f := splitShear_pair N q l K J X (le_trans Common.one_le_two hp) hy
  have g := triangular_eq p N one q (.eqRefl (unit p one)) f (.eqRefl (unit p q))
  exact mul_eq _ _ _ _ (mul_eq _ _ _ _ (.eqRefl _) (mul_eq _ _ _ _ (.eqRefl _) g)) (.eqRefl _)

#print axioms properLine_width
#print axioms properLine_product

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
