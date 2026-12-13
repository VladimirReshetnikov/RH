import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPackInverse

/-! Cancel a lifted determinant from a vanishing residue product.
The other factor is arbitrary and need not be a reduced word. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthMonicCommutative (monic_raw_product_vector_comm)
open HeckeColengthMonicResidueRepack (monic_raw_residue_tensor_assoc)
open HeckeColengthMonicUnitReading (monic_tensor_unit_search_succeeds)
open HeckeColengthMonicWordLift (prescribedMonicWord lift_monic_word_lt)
open HeckeColengthPackedMinor (modulus width unitWord)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_certified)
open HeckeColengthResidueUnitLaws (certified_left_unit_at)
open HeckeColengthResidueZeroFold (product_vector_zero)
open TerminalJetResidueProducts (zeroCoordinates zero_coordinates_at zero_coordinates_congr)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem lift_cancel_at (p D S H X I Y l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D)
    (hl : Γ ⊢[PRAAx] lt l D) :
    let P := liftPacket p D S H
    (Γ ⊢[PRAAx] liftMul p D S H X I ≐ unit P) →
    (Γ ⊢[PRAAx] zeroCoordinates (liftMul p D S H X Y) (width P)) →
    (Γ ⊢[PRAAx] rem (entry Y l) (pw p (succ H)) ≐ zero) := by
  intro P inv van
  let q := pw p (succ H)
  let F := prescribedMonicWord p (succ H) D
  let C := liftTensor p D H
  let T := productTable P C
  have hq := le_trans hp.andE₁ (le_base_pw (Common.one_le_succ H))
  have pos := le_trans Common.one_le_two hq
  have fit : Γ ⊢[PRAAx] lt F (pw q D) := lift_monic_word_lt _ _ _ _ pos
  have unitOK := raw_packet_tensor_unit_certified q D C S
    (monic_tensor_unit_search_succeeds q D F hq hD fit)
  have fields := lift_fields (Γ := Γ) p D S H
  have live := lt_congr (.eqRefl _) fields.andE₂.eqSymm hl
  have left := certified_left_unit_at P C (unitWord P) Y l (lift_positive p D S H hp) unitOK live
  have inverse : Γ ⊢[PRAAx] liftMul p D S H I X ≐ unit P :=
    (monic_raw_product_vector_comm q D F S I X pos hD).eqTrans inv
  have eq : Γ ⊢[PRAAx] liftMul p D S H I (liftMul p D S H X Y) ≐ liftMul p D S H (unit P) Y := by
    refine (monic_raw_residue_tensor_assoc q D F S I X Y hq hD fit).eqSymm.eqTrans ?_
    change Γ ⊢[PRAAx] liftMul p D S H (liftMul p D S H I X) Y ≐ liftMul p D S H (unit P) Y
    ipra_congr (liftMul (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
      with [.eqRefl p,.eqRefl D,.eqRefl S,.eqRefl H,inverse,.eqRefl Y]
  have gone := product_vector_zero (modulus P) T (width P) I (liftMul p D S H X Y) (.orI₂ van)
  exact (congrAp2 remF (.eqRefl _) fields.andE₁.eqSymm).eqTrans
    (left.eqSymm.eqTrans (zero_coordinates_at _ _ _ (zero_coordinates_congr _ eq gone) live))

/-- Removing the determinant costs no prime powers. -/
theorem lift_det_cancel_at (p D S H A m Y l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D)
    (ha : Γ ⊢[PRAAx] unimodular (packet p D S) (tensor p D) A m)
    (hl : Γ ⊢[PRAAx] lt l D)
    (van : Γ ⊢[PRAAx] zeroCoordinates (liftMul p D S H (liftDet p D S H A m) Y)
      (width (liftPacket p D S H))) :
    Γ ⊢[PRAAx] rem (entry Y l) (pw p (succ H)) ≐ zero :=
  lift_cancel_at p D S H _ _ Y l hp hD hl (lift_det_inverse p D S H A m hp hD ha) van

#print axioms lift_cancel_at
#print axioms lift_det_cancel_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
