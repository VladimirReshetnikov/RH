import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumSignedPhaseAdd
import IPRADerivations.DiophantineNumberTheory.MinkowskiCenters

/-! Positive displacements below the next Euclidean cut retain the
literal centered indexing, including for negative representatives. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiQuotientInterval

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (quotient remainder euclidean)
open LeanProofs.IPRA.DiophantineNumberTheory.MinkowskiCenters (integer_cancel)
open TerminalVacuumSignedPhaseAdd (remainder_nat)
open TerminalVacuumSignedPhaseMod (same_residue)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A literal one-sided interval test suffices to use the common-center
complex estimate. -/
theorem stays (N v : PTm n) (b : ZT n) (hN : Γ ⊢[PRAAx] le one N)
    (room : Γ ⊢[PRAAx] lt (remainder b N+v) N) :
    Γ ⊢[PRAAx] ZT.eq (quotient b N) (quotient (b+ZT.ofNat v) N) := by
  let b' := b+ZT.ofNat v
  let r := remainder b N+v
  have initial := (euclidean b N hN).andE₁
  have moved := (euclidean b' N hN).andE₁
  have eq : Γ ⊢[PRAAx] ZT.eq (b'-ZT.ofNat r) (ZT.ofNat N*quotient b N) := by
    ipra_lc [b',r] ZT.toZ_eq initial
  have reduced := (div_mod_unique_at (Common.pos_of_one_le' N hN)
    (show Γ ⊢[PRAAx] r ≐ N*zero+r by ipra_ring) room).andE₂
  have atR := (same_residue N b' (ZT.ofNat r) (quotient b N) hN eq).eqTrans
    ((remainder_nat N r hN).eqTrans reduced)
  apply integer_cancel N _ _ hN
  ipra_lc [b',r] ZT.toZ_eq moved-ZT.toZ_eq initial+natEq atR

#print axioms stays

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiQuotientInterval
