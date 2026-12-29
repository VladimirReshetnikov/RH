import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameScale
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedResidualReduction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTriangularHorner

/-! # Vanishing of a scaled summand under reduction

When the scalar vanishes at a divisor of the modulus, reduction of
the scaling map leaves just the complementary projection. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports


variable {n : ℕ} {Γ : List (Fm PTm n)} {p Q a : PTm n}

theorem changeBase_frameScale_zero (m k X Y : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hQ : Γ ⊢[PRAAx] le two Q) (div : Γ ⊢[PRAAx] dvd p Q) (ha : Γ ⊢[PRAAx] dvd p a) :
    Γ ⊢[PRAAx] changeBase Q p m m (frameScale Q m k X Y a) ≐
      residual p m k (changeBase Q p m k X) (changeBase Q p k m Y) := by
  have h := le_trans Common.one_le_two hp
  have u := le_trans Common.one_le_two hQ
  let D := mul Q m k k X (scalarMatrix Q k a)
  have vanish : Γ ⊢[PRAAx] changeBase Q p m k D ≐ zero :=
    ipra_chain [changeBase_mul _ _ _ _ _ h u div,
      mul_eq _ _ _ _ (.eqRefl _) ((changeBase_scalarMatrix k a hp hQ div).eqTrans
        (scalarMatrix_eq_zero_of_rem_zero k a hp ha)),mul_zero _ _ _ _ h]
  have z : Γ ⊢[PRAAx] changeBase Q p m m (mul Q m k m D Y) ≐ zero :=
    ipra_chain [changeBase_mul _ _ _ _ _ h u div, mul_eq _ _ _ _ vanish (.eqRefl _),
      zero_mul_matrix _ _ _ _ h]
  exact ipra_chain [changeBase_add _ _ _ _ h u div,
    add_eq _ _ _ (changeBase_residual m k X Y hp hQ div) z,
    add_zero h (residual_lt _ _ _ _ h)]

#print axioms changeBase_frameScale_zero

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
