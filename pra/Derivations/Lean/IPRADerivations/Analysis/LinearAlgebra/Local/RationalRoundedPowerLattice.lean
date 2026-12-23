import IPRADerivations.Analysis.LinearAlgebra.Local.RationalScaledPowerLattice
import IPRADerivations.Foundations.SignedRounding

/-! # A local auxiliary power can absorb a fractional loss

The power P used for the determinant is fixed. A lattice for the
larger power P (b + 1) may lose b units of valuation.
The auxiliary power and the error can be chosen prime by prime.
-/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.Analysis.RationalLocalLattice

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.SignedRounding (discrete)
open RationalArithmetic (multiply)
open RationalCyclicAction renaming power → matrixPower
open RationalMatrixScaling (scaleMat)
open RationalPrimeValuation (nonzero value value_power)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalScalarPowerGaussianEmbedding renaming power → scalarPower

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem rounded_product_floor (p M e P g u v b : PTm n) (t : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (he : Γ ⊢[PRAAx] le one e)
    (hm : Γ ⊢[PRAAx] nonzero (determinant M e))
    (hg : Γ ⊢[PRAAx] nonzero g) (hv : Γ ⊢[PRAAx] nonzero v)
    (stable : Γ ⊢[PRAAx] scaledLattice p
      (matrixPower (scaleMat (multiply (scalarPower g u) v) M e e) e (e*(P*succ b))) e
      (ZT.ofNat (succ b)*t - ZT.ofNat b)) :
    Γ ⊢[PRAAx] zle t (value p (scalarPower (determinant M e) P) +
      ZT.ofNat (e*P)*(ZT.ofNat u*value p g + value p v)) := by
  have low := scaled_product_floor p M e (P*succ b) g u v _ hp he hm hg hv stable
  apply discrete _ _ b
  ipra_zle zsl low with 𝔞 (succ b)*ZT.toZ_eq (value_power p _ P hp hm).andE₂ -
    ZT.toZ_eq (value_power p _ (P*succ b) hp hm).andE₂

#print axioms rounded_product_floor

end LeanProofs.IPRA.Analysis.RationalLocalLattice
