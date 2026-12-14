import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectVector

/-! Absorb the scalar p into the factor X^I when X^D = pU and UV = 1.
The unit in a packed quotient acts by reducing the input coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open HeckeColengthMonicResidueRepack (monic_raw_residue_tensor_assoc)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicUnitReading (monic_tensor_unit_search_succeeds)
open HeckeColengthPackedMinor (modulus width unitWord)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields raw_packet_modulus_positive
  raw_packet_tensor_unit_certified)
open HeckeColengthResidueAlgebra (fold_length_congr product_congr packed_vectors_eq_of_entries)
open HeckeColengthResidueScalar (scalar_vector_multiply)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthResidueUnitLaws (certified_left_unit_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem monic_unit_action (Q D R S H : PTm n) (hQ : Γ ⊢[PRAAx] le two Q)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw Q D)) :
    Γ ⊢[PRAAx] monicMul Q D R S (unit (monicPacket Q D R S)) H ≐ scalarVector Q D one H := by
  let P := monicPacket Q D R S
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) Q D (monicProductWord Q D R) S
  have right : Γ ⊢[PRAAx] scalarVector (modulus P) (width P) one H ≐ scalarVector Q D one H := by
    unfold P
    ipra_rw [fields.andE₁,fields.andE₂.andE₁] using [subst_scalarVector]
  refine Prf.eqTrans ?_ right
  refine packed_vectors_eq_of_entries (width P) _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  unfold P
  ipra_enter [hl] with [hQ,hD,hR] using [width,modulus,subst_monicPacket,subst_monicMul,
    subst_unit,subst_scalarVector]
  ipra_scope l sh Δ shifting [Q,D,R,S,H]
  let C := monicProductWord Q' D' R'
  let M := monicPacket Q' D' R' S'
  have pos := raw_packet_modulus_positive Q' D' C S' (le_trans Common.one_le_two hQ)
  have cert := raw_packet_tensor_unit_certified Q' D' C S'
    (monic_tensor_unit_search_succeeds Q' D' R' hQ hD hR)
  exact (certified_left_unit_at M C (unitWord M) H' l pos cert hl).eqTrans
    (project_at _ _ _ _ hl).eqSymm

def kernelScale (Q D R S I X V H : PTm n) :=
  monicMul Q D R S (monicPower Q D R S X (monus D I)) (monicMul Q D R S V H)
ipra_subst kernelScale [subst_monicMul,subst_monicPower]

/-- The factorization also covers I = 0 and I = D, with arbitrary H. -/
theorem kernel_scale (Q D R S p I X U V H : PTm n) (hQ : Γ ⊢[PRAAx] le two Q)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw Q D))
    (leID : Γ ⊢[PRAAx] le I D)
    (root : Γ ⊢[PRAAx] monicPower Q D R S X D ≐ scalarVector Q D p U)
    (inverse : Γ ⊢[PRAAx] monicMul Q D R S U V ≐ unit (monicPacket Q D R S)) :
    Γ ⊢[PRAAx] scalarVector Q D p H ≐
      monicMul Q D R S (monicPower Q D R S X I) (kernelScale Q D R S I X V H) := by
  have pos := le_trans Common.one_le_two hQ
  have split := (monic_power_add Q D R S X I (monus D I) hQ hD hR).eqSymm.eqTrans
    ((fold_length_congr (var 1) _ _ _ _ X (eq_add_of_le leID).eqSymm).eqTrans root)
  have act : Γ ⊢[PRAAx] monicMul Q D R S U (monicMul Q D R S V H) ≐ scalarVector Q D one H :=
    (monic_raw_residue_tensor_assoc Q D R S U V H hQ hD hR).eqSymm.eqTrans
      ((product_congr _ _ _ inverse (.eqRefl H)).eqTrans (monic_unit_action Q D R S H hQ hD hR))
  unfold kernelScale
  refine Prf.eqSymm ((monic_raw_residue_tensor_assoc Q D R S _ _ _ hQ hD hR).eqSymm.eqTrans ?_)
  refine (product_congr _ _ _ split (.eqRefl _)).eqTrans
    ((monic_scalar_left Q D R S _ _ _ pos).eqTrans ?_)
  ipra_rw [act,scalar_vector_multiply _ _ _ _ _ pos,Common.mul_one_right] using [subst_scalarVector]

#print axioms monic_unit_action
#print axioms subst_kernelScale
#print axioms kernel_scale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
