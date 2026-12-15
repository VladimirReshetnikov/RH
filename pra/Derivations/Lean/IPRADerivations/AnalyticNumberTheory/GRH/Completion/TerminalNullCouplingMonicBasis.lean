import IPRADerivations.Algebra.FiniteAlgebra.Monic.PowerBasis
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingTwistPower
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicUnitDigits
import IPRADerivations.Algebra.PolynomialWords.BinomialReduction

/-! The searched unit and the action of the generator in a monic packet. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.MonicBasis

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord monicPowerWord subst_monicPowerWord)
open HeckeColengthMonicUnitReading (power_digit)
open HeckeColengthMonicUnitDigits (monic_raw_unit_digit_at)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open HeckeColengthResidueAlgebra (productVector subst_productVector packed_vectors_eq_of_entries)
open HeckeColengthSelectedDeterminant (residueWordVector residue_word_vector_at)
open TerminalRowMultiplicity (subst_digitRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem unit_basis (q D R S : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw q D)) :
    Γ ⊢[PRAAx] unit (monicPacket q D R S) ≐ basis q D zero := by
  let P := monicPacket q D R S
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D (monicProductWord q D R) S
  have e : Γ ⊢[PRAAx] unit P ≐ basis q (width P) zero := by
    refine packed_vectors_eq_of_entries (width P) _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
    unfold P
    ipra_enter [hl] with [hq,hD,hR] using [subst_unit,subst_monicPacket,subst_basis,width,subst_entry]
    ipra_scope l sh Δ shifting [q,D,R,S]
    exact (monic_raw_unit_digit_at q' D' R' S' l hq hD hR hl).eqTrans
      ((residue_word_vector_at q' _ (pw q' zero) l hl).eqTrans (power_digit q' zero l hq)).eqSymm
  refine e.eqTrans ?_
  unfold P
  ipra_rw [fields.andE₂.andE₁] using [subst_basis]

theorem basis_product (q D R S i j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) (hi : Γ ⊢[PRAAx] lt i D) (hj : Γ ⊢[PRAAx] lt j D) :
    Γ ⊢[PRAAx] monicMul q D R S (basis q D i) (basis q D j) ≐
      residueWordVector q D (monicPowerWord q D R i j) := by
  let P := monicPacket q D R S
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D (monicProductWord q D R) S
  exact basis_product_of_dimensions q D R P i j fields.andE₁ fields.andE₂.andE₁ hq hD hR hi hj

#print axioms unit_basis
#print axioms basis_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.MonicBasis
