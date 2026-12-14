import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingTwistPower

/-! A putative inverse after scaling by p persists through powers.
At the defining degree this would make p times the unit a multiple of p². -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open HeckeColengthMonicCommutative (monic_raw_product_vector_comm)
open HeckeColengthMonicResidueRepack (monic_raw_residue_tensor_assoc)
open HeckeColengthResidueAlgebra (product_congr)
open HeckeColengthResidueProductUnits (monic_residue_unit_square)
open HeckeColengthResidueScalar (scalar_vector_multiply)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)

open private scalar_congr from
  IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicWeightedProduct

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem monic_exchange (q F R S A B C D : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] monicMul q F R S (monicMul q F R S A B) (monicMul q F R S C D) ≐
      monicMul q F R S (monicMul q F R S B D) (monicMul q F R S A C) := by
  have assoc := fun a b c => monic_raw_residue_tensor_assoc q F R S a b c hq hF hR
  have comm := fun a b => monic_raw_product_vector_comm q F R S a b (le_trans Common.one_le_two hq) hF
  refine (assoc A B (monicMul q F R S C D)).eqTrans (Prf.eqTrans ?_ (comm (monicMul q F R S A C) (monicMul q F R S B D)))
  refine .eqTrans ?_ (assoc A C (monicMul q F R S B D)).eqSymm
  refine product_congr _ _ _ (.eqRefl _) ?_
  exact (assoc B C D).eqSymm.eqTrans
    ((product_congr _ _ _ (comm B C) (.eqRefl _)).eqTrans (assoc C B D))

theorem monic_twist_iteration (q F R S p X Y i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (start : Γ ⊢[PRAAx] scalarVector q F p (unit (monicPacket q F R S)) ≐
      scalarVector q F p (monicMul q F R S Y X)) :
    Γ ⊢[PRAAx] scalarVector q F p (unit (monicPacket q F R S)) ≐ scalarVector q F p
      (monicMul q F R S (monicPower q F R S Y i) (monicPower q F R S X i)) := by
  ipra_induct i using [subst_scalarVector,subst_unit,subst_monicPacket,subst_monicMul,subst_monicPower]
  · refine scalar_congr _ _ (.eqRefl _) (Prf.eqSymm ?_)
    exact (product_congr _ _ _ (monic_power_zero q F R S Y) (monic_power_zero q F R S X)).eqTrans
      (monic_residue_unit_square q F R S hq hF hR)
  · ipra_step [ih] with [hq,hF,hR,start]
      using [subst_scalarVector,subst_unit,subst_monicPacket,subst_monicMul,subst_monicPower]
    ipra_scope j sh Δ shifting [q,F,R,S,p,X,Y]
    have pos := le_trans Common.one_le_two hq
    let A := monicMul q' F' R' S' (monicPower q' F' R' S' Y' j) (monicPower q' F' R' S' X' j)
    have unital : Δ ⊢[PRAAx] monicMul q' F' R' S' (unit (monicPacket q' F' R' S')) A ≐ A :=
      (monic_raw_residue_tensor_assoc q' F' R' S' _ _ _ hq hF hR).eqSymm.eqTrans
        (product_congr _ _ _ (monic_power_unit q' F' R' S' Y' j hq hF hR) (.eqRefl _))
    refine ih.eqTrans (Prf.eqSymm ?_)
    have pair := (product_congr _ _ _ (monic_power_succ q' F' R' S' Y' j)
      (monic_power_succ q' F' R' S' X' j)).eqTrans
      (monic_exchange q' F' R' S' _ _ _ _ hq hF hR)
    refine (scalar_congr _ _ (.eqRefl p') pair).eqTrans ?_
    refine (monic_scalar_left q' F' R' S' _ _ A pos).eqSymm.eqTrans ?_
    refine (product_congr _ _ _ start.eqSymm (.eqRefl A)).eqTrans ?_
    exact (monic_scalar_left q' F' R' S' p' _ A pos).eqTrans (scalar_congr _ _ (.eqRefl _) unital)

theorem monic_twist_obstruction (q F R S p D X Y U : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (start : Γ ⊢[PRAAx] scalarVector q F p (unit (monicPacket q F R S)) ≐
      scalarVector q F p (monicMul q F R S Y X))
    (root : Γ ⊢[PRAAx] monicPower q F R S X D ≐ scalarVector q F p U) :
    Γ ⊢[PRAAx] scalarVector q F p (unit (monicPacket q F R S)) ≐
      scalarVector q F (p*p) (monicMul q F R S (monicPower q F R S Y D) U) := by
  have pos := le_trans Common.one_le_two hq
  refine (monic_twist_iteration q F R S p X Y D hq hF hR start).eqTrans ?_
  ipra_rw [root,monic_scalar_right _ _ _ _ _ _ _ pos hF] using [subst_scalarVector,subst_monicMul]
  exact scalar_vector_multiply _ _ _ _ _ pos

#print axioms monic_twist_iteration
#print axioms monic_twist_obstruction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
