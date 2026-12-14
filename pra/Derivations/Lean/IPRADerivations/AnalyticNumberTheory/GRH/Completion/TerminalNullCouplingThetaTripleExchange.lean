import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTriple
import IPRADerivations.Combinatorics.FallingFactorial

/-! Exchange two indices while keeping the remaining exponent fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Analysis
open HeckeColengthMonicResidueRepack (monic_raw_residue_tensor_assoc)
open HeckeColengthMonicCommutative (monic_raw_product_vector_comm)
open HeckeColengthResidueAlgebra (product_congr)
open LeanProofs.IPRA.Combinatorics.FallingFactorial (monus_monus_add)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem left_comm (q F R S A B C : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let mul := monicMul q F R S
    Γ ⊢[PRAAx] mul A (mul B C) ≐ mul B (mul A C) := by
  intro mul
  refine (monic_raw_residue_tensor_assoc q F R S A B C hq hF hR).eqSymm.eqTrans ?_
  exact (product_congr _ _ _ (monic_raw_product_vector_comm q F R S A B
    (le_trans Common.one_le_two hq) hF) (.eqRefl C)).eqTrans
    (monic_raw_residue_tensor_assoc q F R S B A C hq hF hR)

theorem triple_exchange (f g h : PTm 2) (q F R S x y z m i j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] inst2 (tripleBody f g h) j (pairT i (tripleData q F R S x y z m)) ≐
      inst2 (tripleBody g f h) i (pairT j (tripleData q F R S y x z m)) := by
  refine (triple_at f g h _ _ _ _ _ _ _ _ _ _).eqTrans
    (Prf.eqTrans ?_ (triple_at g f h _ _ _ _ _ _ _ _ _ _).eqSymm)
  have e : Γ ⊢[PRAAx] monus (monus m i) j ≐ monus (monus m j) i :=
    (monus_monus_add m i j).eqTrans
      ((congrMonus (.eqRefl m) (add_comm i j)).eqTrans (monus_monus_add m j i).eqSymm)
  ipra_rw [e] using [subst_monicMul,subst_inst2]
  exact left_comm _ _ _ _ _ _ _ hq hF hR

#print axioms triple_exchange

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
