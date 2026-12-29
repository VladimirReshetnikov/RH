import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedReductionSum
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearDistribution
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSums

/-! # Addition of shear targets

At modulus P = h q a carry in a lift from q disappears after
multiplication by h. Compare the two labels modulo q first. -/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 14500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {P q h m t R S : PTm n}

theorem shearTarget_zero (m t W h : PTm n) (hp : Γ ⊢[PRAAx] le one P) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] shearTarget q P m t W h zero ≐ zero := by
  have z := (mul_eq P m m t (.eqRefl W) (changeBase_zero m t hp hq)).eqTrans (mul_zero _ _ _ _ hp)
  exact (mul_eq P m t t z (.eqRefl (scalarMatrix P t h))).eqTrans (zero_mul_matrix _ _ _ _ hp)

theorem shearTarget_add (W : PTm n) (hp : Γ ⊢[PRAAx] le two P) (hq : Γ ⊢[PRAAx] le two q)
    (e : Γ ⊢[PRAAx] P ≐ h*q)
    (hr : Γ ⊢[PRAAx] lt R (size q m t)) (hs : Γ ⊢[PRAAx] lt S (size q m t)) :
    Γ ⊢[PRAAx] shearTarget q P m t W h (add q m t R S) ≐
      add P m t (shearTarget q P m t W h R) (shearTarget q P m t W h S) := by
  have u := le_trans Common.one_le_two hp
  have v := le_trans Common.one_le_two hq
  have hd := dvd_of_multiple (e.eqTrans (IPRA.mul_comm _ _))
  let A := shearLabel q P m t W R
  let B := shearLabel q P m t W S
  refine Prf.eqTrans (scalar_eq_of_reduce hp v e (shearLabel_lt q m t W (add q m t R S) u)
    (add_lt m t A B u) ?_) (add_mul m t t A B (scalarMatrix P t h) u)
  exact ipra_chain [shearLabel_reduce W hq u hd (add_lt m t R S v),
    mul_add m m t (changeBase P q m m W) R S v,
    ← add_eq q m t (shearLabel_reduce W hq u hd hr) (shearLabel_reduce W hq u hd hs),
    ← changeBase_add m t A B v u hd]

#print axioms shearTarget_zero
#print axioms shearTarget_add

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
