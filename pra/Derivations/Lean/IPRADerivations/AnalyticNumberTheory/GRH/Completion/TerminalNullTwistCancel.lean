import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTwistInverse

/-! Cancellation needs one detected incoming coefficient and a nonzero
residue of the multiplier. The outgoing vector is already reduced
at the full prime-power precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthMonicResidueRepack (packResidueVector)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthResidueAlgebra (product_vector_at)
open TerminalJetResidueProducts (zeroCoordinates)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem twist_cancel_at (p F S H X Y i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (nz : Γ ⊢[PRAAx] neg (packResidueVector p F X ≐ zero)) (hi : Γ ⊢[PRAAx] lt i F)
    (gone : Γ ⊢[PRAAx] zeroCoordinates (liftMul p F S H X Y) (width (liftPacket p F S H))) :
    Γ ⊢[PRAAx] rem (entry Y i) (pw p (succ H)) ≐ zero :=
  lift_cancel_at p F S H X _ Y i hp hF hi (twist_inverse p F S H X hp hF nz) gone

theorem twist_reduced (p F S H X Y i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt i F) :
    Γ ⊢[PRAAx] rem (entry (liftMul p F S H X Y) i) (pw p (succ H)) ≐ entry (liftMul p F S H X Y) i := by
  let P := liftPacket p F S H
  have fields := lift_fields (Γ := Γ) p F S H
  have bound := lt_congr (.eqRefl _) fields.andE₂.eqSymm hi
  have pos := lift_positive p F S H hp
  have read := product_vector_at (modulus P) (productTable P (liftTensor p F H)) (width P) X Y i bound
  have small := lt_congr read.eqSymm fields.andE₁ (rem_lt _ _ pos)
  exact (Division.div_mod_of_lt (Common.pos_of_one_le (le_congr (.eqRefl _) fields.andE₁ pos)) small).andE₂

theorem twist_survives (p F S H X Y i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (nz : Γ ⊢[PRAAx] neg (packResidueVector p F X ≐ zero)) (hi : Γ ⊢[PRAAx] lt i F)
    (live : Γ ⊢[PRAAx] neg (rem (entry Y i) (pw p (succ H)) ≐ zero)) :
    Γ ⊢[PRAAx] neg (zeroCoordinates (liftMul p F S H X Y) (width (liftPacket p F S H))) :=
  .impI (live.wk.impE (twist_cancel_at p F S H X Y i hp.wk hF.wk nz.wk hi.wk Prf.hyp0))

#print axioms twist_cancel_at
#print axioms twist_reduced
#print axioms twist_survives

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
