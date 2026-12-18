import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearTransport

/-! # Conjugating a product with a transported shear -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N t K J : PTm n}

theorem conjugate_product (A B : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (b : Γ ⊢[PRAAx] basisChange p N K J) :
    Γ ⊢[PRAAx] conjugate p N K J (mul p N N N A B) ≐
      mul p N N N (conjugate p N K J A) (conjugate p N K J B) := by
  have u := le_trans Common.one_le_two hp
  refine Prf.eqSymm ((mul_assoc _ _ _ _ _ _ _ u).eqSymm.eqTrans ?_)
  exact mul_eq _ _ _ _ ((mul_assoc _ _ _ _ _ _ _ u).eqSymm.eqTrans
    ((mul_eq _ _ _ _ (conjugate_mul _ hp b.andE₂.andE₂) (.eqRefl _)).eqTrans
      (mul_assoc _ _ _ _ _ _ _ u))) (.eqRefl _)

theorem transportShear_product (A X : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ one+t) (b : Γ ⊢[PRAAx] basisChange p N K J)
    (h : Γ ⊢[PRAAx] fixesFirst p N K) :
    Γ ⊢[PRAAx] conjugate p N K J (mul p N N N A (shear p N t (transportShear p N t J K X))) ≐
      mul p N N N (conjugate p N K J A) (shear p N t X) := by
  have u := le_trans Common.one_le_two hp
  have r := basisChange_reverse hp b
  have a : Γ ⊢[PRAAx] basisChange p N J K := .andI b.andE₂.andE₁ (.andI b.andE₁ r)
  have e := transportShear_eq X hp hn a (first_inverse hp h b.andE₂.andE₂)
  refine (conjugate_product _ _ hp b).eqTrans (mul_eq _ _ _ _ (.eqRefl _) ?_)
  exact (mul_eq _ _ _ _ (mul_eq _ _ _ _ (.eqRefl _) e) (.eqRefl _)).eqTrans
    (conjugate_inverse hp r (shear_lt _ u hn))

#print axioms conjugate_product
#print axioms transportShear_product

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
