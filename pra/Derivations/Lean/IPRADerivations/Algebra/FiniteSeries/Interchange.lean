import IPRADerivations.Algebra.FiniteSeries.Tables

/-! # Exchange the middle factors in a product of four truncated series -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_mul_interchange (q F R S N A B C D : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let mul := jetMul q F R S N
    Γ ⊢[PRAAx] mul (mul A B) (mul C D) ≐ mul (mul A C) (mul B D) := by
  intro mul
  have assoc := fun X Y Z => jet_mul_assoc q F R S N X Y Z hq hF hR
  refine (assoc A B (mul C D)).eqTrans (Prf.eqTrans ?_ (assoc A C (mul B D)).eqSymm)
  refine jet_mul_congr _ _ _ _ _ (.eqRefl _) ?_
  refine (assoc B C D).eqSymm.eqTrans (Prf.eqTrans ?_ (assoc C B D))
  exact jet_mul_congr _ _ _ _ _ (jet_mul_comm _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF)
    (.eqRefl _)

#print axioms jet_mul_interchange

end LeanProofs.IPRA.Algebra.FiniteSeries
