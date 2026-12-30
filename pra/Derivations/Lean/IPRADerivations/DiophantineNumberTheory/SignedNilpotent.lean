import IPRADerivations.DiophantineNumberTheory.SignedMultiples
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.GeometricResidues

/-! # Cancellation of one minus a nilpotent residue

If P divides r^k, the sum of the first k powers of r is an inverse
of 1−r modulo P. Telescoping gives the quotient of z by P directly
from the quotients of (1−r)z and r^k. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.GeometricResidues
  (series telescoping)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem nilpotent_cancel (P r k : PTm n) (z : ZT n)
    (hp : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] dvd P (pw r k))
    (h : Γ ⊢[PRAAx] remainder (z - ZT.ofNat r * z) P ≐ zero) :
    Γ ⊢[PRAAx] remainder z P ≐ zero := by
  refine zero_of_multiple (ZT.ofNat (series r k) * quotient (z - ZT.ofNat r * z) P +
    ZT.ofNat (quo (pw r k) P) * z) hp ?_
  ipra_lc 𝔞 (series r k) * ZT.toZ_eq (multiple_of_zero hp h) +
    ZT.toZ Γ z * natEq (telescoping r k) + ZT.toZ Γ z * natEq (factor_of_dvd hd)

#print axioms nilpotent_cancel

end LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean
