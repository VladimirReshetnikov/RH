import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearFrame
import IPRADerivations.Core.Chain
import IPRADerivations.Core.Conjunction

/-! # A line and a quotient preserved by products

V is a column and F maps the ambient space to the quotient.
Keep the action on each of them explicit. Only the quotient
action must be invertible. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m t V F A B D E U W : PTm n}

theorem intertwine_product (h : Γ ⊢[PRAAx] le one p)
    (a : Γ ⊢[PRAAx] mul p m m t A V ≐ mul p m t t V D)
    (b : Γ ⊢[PRAAx] mul p m m t B V ≐ mul p m t t V E) :
    Γ ⊢[PRAAx] mul p m m t (mul p m m m A B) V ≐ mul p m t t V (mul p t t t D E) :=
  ipra_chain [mul_assoc _ _ _ _ _ _ _ h, mul_eq _ _ _ _ (.eqRefl _) b,
    ← mul_assoc _ _ _ _ _ _ _ h, mul_eq _ _ _ _ a (.eqRefl _), mul_assoc _ _ _ _ _ _ _ h]

def lineFlag (p m t V F A D U : PTm n) :=
  mul p m m one A V ≐ mul p m one one V D ⋏
  mul p t m m F A ≐ mul p t t m U F ⋏
  lt U (size p t t) ⋏ frameTest p t t U ≐ one

ipra_subst lineFlag [subst_mul,subst_size,subst_frameTest]

theorem lineFlag_product (hp : Γ ⊢[PRAAx] le two p)
    (a : Γ ⊢[PRAAx] lineFlag p m t V F A D U)
    (b : Γ ⊢[PRAAx] lineFlag p m t V F B E W) :
    Γ ⊢[PRAAx] lineFlag p m t V F (mul p m m m A B) (mul p one one one D E) (mul p t t t U W) := by
  ipra_obtain ⟨av,fa,_,au⟩ := a
  ipra_obtain ⟨bv,fb,hw,bw⟩ := b
  have h := le_trans Common.one_le_two hp
  exact ipra_and [intertwine_product h av bv,(intertwine_product h fa.eqSymm fb.eqSymm).eqSymm,
    mul_lt _ _ _ _ _ h,frameTest_mul hp hw au bw]

theorem lineFlag_zero_left (hp : Γ ⊢[PRAAx] le two p)
    (a : Γ ⊢[PRAAx] lineFlag p m t V F A zero U)
    (b : Γ ⊢[PRAAx] lineFlag p m t V F B E W) :
    Γ ⊢[PRAAx] lineFlag p m t V F (mul p m m m A B) zero (mul p t t t U W) := by
  have c := lineFlag_product hp a b
  ipra_rw [zero_mul_matrix one one one E (le_trans Common.one_le_two hp)] at c using [subst_lineFlag]
  exact c

theorem lineFlag_zero_right (hp : Γ ⊢[PRAAx] le two p)
    (a : Γ ⊢[PRAAx] lineFlag p m t V F A D U)
    (b : Γ ⊢[PRAAx] lineFlag p m t V F B zero W) :
    Γ ⊢[PRAAx] lineFlag p m t V F (mul p m m m A B) zero (mul p t t t U W) := by
  have c := lineFlag_product hp a b
  ipra_rw [mul_zero one one one D (le_trans Common.one_le_two hp)] at c using [subst_lineFlag]
  exact c

#print axioms intertwine_product
#print axioms lineFlag_product
#print axioms lineFlag_zero_left
#print axioms lineFlag_zero_right

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
