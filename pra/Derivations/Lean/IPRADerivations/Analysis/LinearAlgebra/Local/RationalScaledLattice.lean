import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralLattice

/-! # Valuation of an action preserving a lattice after scaling

A signed lower bound per dimension follows from stability of any full
local lattice. The basis determinant cancels under conjugation.
-/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.Analysis.RationalLocalLattice

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalPrimeValuation (nonzero value ratio subst_ratio)
open RationalPrimeValuationOrder (atLeast_zero_of_integral)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Some full local lattice is stable under `p^(-t) A`. -/
def scaledLattice (p A m : PTm n) (t : ZT n) :=
  integralInLattice p (scaleMat (ratio p t.neg t.pos) A m m) m

ipra_subst scaledLattice [subst_integralInLattice,subst_scaleMat,subst_ratio]

theorem scaled_lattice_floor (p A m : PTm n) (t : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hn : Γ ⊢[PRAAx] nonzero (determinant A m))
    (stable : Γ ⊢[PRAAx] scaledLattice p A m t) :
    Γ ⊢[PRAAx] zle (ZT.ofNat m*t) (value p (determinant A m)) := by
  unfold scaledLattice at stable
  have eq := determinant_scaleMat_ratio_val p A m t.neg t.pos hp hn
  have pos := (atLeast_zero_of_integral hp (lattice_integral_det hp stable)).impE eq.andE₁
  have v : Γ ⊢[PRAAx] ZT.eq
      (value p (determinant (scaleMat (ratio p t.neg t.pos) A m m) m))
      (ZT.ofNat m*(-t) + value p (determinant A m)) := eq.andE₂
  ipra_zle zsl pos with -ZT.toZ_eq v

#print axioms scaled_lattice_floor

end LeanProofs.IPRA.Analysis.RationalLocalLattice
