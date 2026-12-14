import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCorrectionSum
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueAdd

/-! Distribute products and scalar sums in the monic residue algebra.
Only positivity of the modulus is needed for these identities. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open HeckeColengthResidueAdd (sumVector subst_sumVector sum_vector_at product_vector_add_left
  product_vector_add_right)
open HeckeColengthResidueAlgebra (subst_productVector packed_vectors_eq_of_entries)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem mul_add_vec (q F R S A B C : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] monicMul q F R S A (sumVector q F B C) ≐
      sumVector q F (monicMul q F R S A B) (monicMul q F R S A C) := by
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q F (monicProductWord q F R) S
  dsimp only [monicMul,monicPacket]
  ipra_rw [fields.andE₁,fields.andE₂.andE₁] using [subst_sumVector,subst_productVector]
  exact product_vector_add_right _ _ _ _ _ _ hq

theorem add_mul_vec (q F R S A B C : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] monicMul q F R S (sumVector q F A B) C ≐
      sumVector q F (monicMul q F R S A C) (monicMul q F R S B C) := by
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q F (monicProductWord q F R) S
  dsimp only [monicMul,monicPacket]
  ipra_rw [fields.andE₁,fields.andE₂.andE₁] using [subst_sumVector,subst_productVector]
  exact product_vector_add_left _ _ _ _ _ _ hq

theorem scalar_add_vec (q F a b A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] scalarVector q F (a+b) A ≐
      sumVector q F (scalarVector q F a A) (scalarVector q F b A) := by
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hq] using [subst_scalarVector,subst_sumVector]
  ipra_scope l sh Δ shifting [q,F,a,b,A]
  have pos := Common.pos_of_one_le hq
  refine (scalar_vector_at _ _ _ _ _ hl).eqTrans ((congrAp2 remF (add_mul _ _ _) (.eqRefl _)).eqTrans ?_)
  exact ((sum_vector_at _ _ _ _ _ hl).eqTrans (rem_add_congr pos
    (rem_eq_of_eq_rem pos (scalar_vector_at q' F' a' A' l hl))
    (rem_eq_of_eq_rem pos (scalar_vector_at q' F' b' A' l hl)))).eqSymm

#print axioms mul_add_vec
#print axioms add_mul_vec
#print axioms scalar_add_vec

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
