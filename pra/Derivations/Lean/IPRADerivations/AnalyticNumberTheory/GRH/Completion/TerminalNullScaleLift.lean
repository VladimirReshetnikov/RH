import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSparseLinear

/-! Pass a scalar through the common determinant factor at a fixed
precision. Only the right input needs a coordinatewise readback. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open TerminalJetResidueProducts (scaledCoordinates subst_scaledCoordinates product_coordinate_scale_left)
open HeckeColengthResidueAlgebra (product_vector_at)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem lift_scale_right_at (p F S H X Y Z c l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hl : Γ ⊢[PRAAx] lt l F)
    (scale : Γ ⊢[PRAAx] scaledCoordinates (pw p (succ H)) F c Y Z) :
    Γ ⊢[PRAAx] entry (liftMul p F S H X Z) l ≐ rem (c * entry (liftMul p F S H X Y) l) (pw p (succ H)) := by
  let P := liftPacket p F S H
  let T := productTable P (liftTensor p F H)
  have fields := lift_fields (Γ := Γ) p F S H
  have inside := lt_congr (.eqRefl _) fields.andE₂.eqSymm hl
  have data : Γ ⊢[PRAAx] scaledCoordinates (modulus P) (width P) c Y Z := by
    ipra_rw [fields.andE₁,fields.andE₂] using [subst_scaledCoordinates]
    exact scale
  have read (V : PTm n) := (entry_congr (lift_comm p F S H X V hp hF) (.eqRefl l)).eqTrans
    (product_vector_at (modulus P) T (width P) V X l inside)
  exact (read Z).eqTrans ((product_coordinate_scale_left _ _ _ _ _ _ c l
    (lift_positive _ _ _ _ hp) data).eqTrans
    (congrAp2 remF (congrMul (.eqRefl c) (read Y).eqSymm) fields.andE₁))

#print axioms lift_scale_right_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
