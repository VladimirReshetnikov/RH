import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingMonicWeighted
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingRawVector

/-! Multiply the original source sum by a parameter power without changing the scalar weights. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open HeckeColengthResidueAlgebra (product_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector scalarVector subst_scalarVector)
open HeckeColengthMonicResidueRepack (monic_raw_residue_tensor_assoc)
open HeckeColengthMonicCommutative (monic_raw_product_vector_comm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace SourcePlan

variable (s : SourcePlan) (a : FamilyNetwork 1)

def leftProduct (q F R S A : PTm 1) (Z : PTm 2) :=
  monicMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift A) Z

private theorem read_term {Γ : List (Fm PTm 2)} (Z : PTm 2) (j : PTm 1) :
    Γ ⊢[PRAAx] inst2 (inst2 Z (var 0 : PTm 2) (sndT (var 1))) (var 0)
      (pairT (Syn.shift j) (var 1)) ≐ Z := by
  have ev := congrInst2 (Γ := Γ) Z (.eqRefl (var 0)) (snd_pair (Syn.shift j) (var 1))
  have idx : inst2 Z (var 0 : PTm 2) (var 1) = Z := by
    simpa only [Syn.shift,Syn.subst_var,Fin.succ_zero_eq_one] using source_index Z
  rw [idx] at ev
  change Γ ⊢[PRAAx] Syn.subst ![var 0,pairT (Syn.shift j) (var 1)]
    (inst2 Z (var 0 : PTm 2) (sndT (var 1))) ≐ Z
  simpa only [subst_inst2,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using ev

theorem raw_product {Δ : List (Fm PTm 1)} (b d j F R S A : PTm 1) (Z : PTm 2)
    (hq : Δ ⊢[PRAAx] le one (pw a.p (d+d))) (hF : Δ ⊢[PRAAx] le one F) :
    Δ ⊢[PRAAx] monicMul (pw a.p (d+d)) F R S A (s.rawVector a b d j F Z) ≐
      s.rawVector a b d j F (leftProduct (pw a.p (d+d)) F R S A Z) := by
  refine monic_weighted _ _ _ _ _ _ _ _ _ _ hq hF ?_
  ipra_enter [_ht] using [subst_pairT]
  have tail := read_term (Γ := lt (var 0) (Syn.shift s.size) :: Δ.map Fm.shift)
    (leftProduct (pw a.p (d+d)) F R S A Z) j
  simp only [leftProduct,Syn.shift,pw,subst_ap2,PTm.subst_add] at tail ⊢
  exact (product_congr _ _ _ (.eqRefl _) (read_term Z j)).eqTrans tail.eqSymm

end SourcePlan

#print axioms SourcePlan.raw_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
