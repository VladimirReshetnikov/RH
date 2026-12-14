import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingTwistPower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSparseLinear

/-! Move one common multiplier through a weighted sum in the same packed monic algebra. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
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
open HeckeColengthMonicWeightedProduct (monic_raw_product_weighted)
open HeckeColengthMonicResidueRepack (monic_raw_residue_tensor_assoc)
open HeckeColengthMonicCommutative (monic_raw_product_vector_comm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem monic_weighted (w f g : PTm 2) (q F R S A N x : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      monicMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift A)
        (inst2 f (var 0) (Syn.shift x)) ≐ inst2 g (var 0) (Syn.shift x))) :
    Γ ⊢[PRAAx] monicMul q F R S A (weightedVector w f q F N x) ≐ weightedVector w g q F N x := by
  let P := monicPacket q F R S
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q F (monicProductWord q F R) S
  have eq (v : PTm 2) :
      Γ ⊢[PRAAx] weightedVector w v (modulus P) (width P) N x ≐ weightedVector w v q F N x := by
    unfold P monicPacket
    ipra_rw [fields.andE₁,fields.andE₂.andE₁] using [subst_weightedVector]
  refine (product_congr _ _ _ (.eqRefl A) (eq f).eqSymm).eqTrans (Prf.eqTrans ?_ (eq g))
  apply monic_raw_product_weighted w f w g q F R S A N x x hq hF
  change Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
    (inst2 w (var 0) (Syn.shift x) ≐ inst2 w (var 0) (Syn.shift x)) ⋏
    HeckeColengthResidueAlgebra.productVector (Syn.shift (modulus P))
      (Syn.shift (productTable P (monicProductWord q F R))) (Syn.shift (width P))
      (Syn.shift A) (inst2 f (var 0) (Syn.shift x)) ≐ inst2 g (var 0) (Syn.shift x))
  refine .allI (.impI (.andI (.eqRefl _) ?_))
  simpa only [P,Syn.shift,monicMul,subst_monicPacket,subst_monicProductWord,subst_productTable,
    width,modulus,subst_fstT,subst_sndT] using h.allOpen.wk.impE Prf.hyp0

#print axioms monic_weighted

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
