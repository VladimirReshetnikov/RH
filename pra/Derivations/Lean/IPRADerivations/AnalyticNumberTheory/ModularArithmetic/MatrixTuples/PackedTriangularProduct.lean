import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHorizontalProduct
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTriangular

/-! # The product of two block triangular matrices -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N k t D X T E Y U : PTm n}

theorem triangular_eq (p N k t : PTm n) (hd : Γ ⊢[PRAAx] D ≐ E)
    (hx : Γ ⊢[PRAAx] X ≐ Y) (ht : Γ ⊢[PRAAx] T ≐ U) :
    Γ ⊢[PRAAx] triangular p N k t D X T ≐ triangular p N k t E Y U :=
  horizontal_eq _ _ _ (vertical_eq _ _ _ _ hd (.eqRefl _)) (vertical_eq _ _ _ _ hx ht)

theorem triangular_identity (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] N ≐ k+t) :
    Γ ⊢[PRAAx] triangular p N k t (unit p k) zero (unit p t) ≐ unit p N := by
  have u := le_trans Common.one_le_two hp
  exact (horizontal_eq _ _ _ (unit_mul hp (vertical_lt _ _ _ u hn)).eqSymm
    (unit_mul hp (vertical_lt _ _ _ u hn)).eqSymm).eqTrans (horizontal_eta hp hn (unit_lt _ u))

theorem triangular_product (D X T E Y U : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ k+t) :
    Γ ⊢[PRAAx] mul p N N N (triangular p N k t D X T) (triangular p N k t E Y U) ≐
      triangular p N k t (mul p k k k D E) (add p k t (mul p k k t D Y) (mul p k t t X U))
        (mul p t t t T U) := by
  have u := le_trans Common.one_le_two hp
  refine (mul_horizontal _ _ hp hn (vertical_lt _ _ _ u hn) (vertical_lt _ _ _ u hn)).eqTrans ?_
  refine horizontal_eq _ _ _ ((triangular_mul _ _ _ _ _ _ u hn).eqTrans ?_)
    (triangular_mul _ _ _ _ _ _ u hn)
  exact vertical_eq _ _ _ _ ((add_eq _ _ _ (.eqRefl _) (mul_zero _ _ _ _ u)).eqTrans
    (add_zero u (mul_lt _ _ _ _ _ u))) (mul_zero _ _ _ _ u)

#print axioms triangular_identity
#print axioms triangular_product

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
