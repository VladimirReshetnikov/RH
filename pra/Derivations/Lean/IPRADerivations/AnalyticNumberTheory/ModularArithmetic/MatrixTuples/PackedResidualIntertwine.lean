import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedResidualReduction

/-! # Preserving the kernel of a reduced map

When the reduced map is I − V L with L V = I, its kernel is the
image of V. An intertwining square before reduction therefore gives
an explicit action on V, obtained by applying L. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports


variable {n : ℕ} {Γ : List (Fm PTm n)} {Q p m k t V L B C F E : PTm n}

theorem changeBase_intertwine (hp : Γ ⊢[PRAAx] le one p) (hQ : Γ ⊢[PRAAx] le one Q)
    (div : Γ ⊢[PRAAx] dvd p Q) (red : Γ ⊢[PRAAx] changeBase Q p t m F ≐ E)
    (eq : Γ ⊢[PRAAx] mul Q t m m F B ≐ mul Q t t m C F) :
    Γ ⊢[PRAAx] mul p t m m E (changeBase Q p m m B) ≐ mul p t t m (changeBase Q p t t C) E :=
  ipra_chain [mul_eq _ _ _ _ red.eqSymm (.eqRefl _), ← changeBase_mul _ _ _ _ _ hp hQ div,
    changeBase_eq _ _ _ _ eq, changeBase_mul _ _ _ _ _ hp hQ div,
    mul_eq _ _ _ _ (.eqRefl _) red]

theorem residual_intertwine (hp : Γ ⊢[PRAAx] le two p) (hv : Γ ⊢[PRAAx] lt V (size p m k))
    (lv : Γ ⊢[PRAAx] mul p k m k L V ≐ unit p k)
    (eq : let P := residual p m k V L
      Γ ⊢[PRAAx] mul p m m m P B ≐ mul p m m m C P) :
    let W := mul p m m k B V
    Γ ⊢[PRAAx] W ≐ mul p m k k V (mul p k m k L W) := by
  have h := le_trans Common.one_le_two hp
  refine (residual_factor hp (mul_lt m m k B V h) ?_).eqSymm
  exact ipra_chain [← mul_assoc _ _ _ _ _ _ _ h, mul_eq _ _ _ _ eq (.eqRefl _),
    mul_assoc _ _ _ _ _ _ _ h, mul_eq _ _ _ _ (.eqRefl _) (residual_kills hp hv lv),
    mul_zero _ _ _ _ h]

#print axioms changeBase_intertwine
#print axioms residual_intertwine

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
