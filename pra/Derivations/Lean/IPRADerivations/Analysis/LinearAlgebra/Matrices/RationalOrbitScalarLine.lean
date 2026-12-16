import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitExceptions
import IPRADerivations.Combinatorics.WeightedTests.SpreadFirstBlock

/-! # Excluding scalar translates from both weighted sums

The terminal sum omits the image of the two tables and group index.
The open sum omits any action preserving the first isotropic line at
the vacant place, independently of the enumeration. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8200

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.OrbitTests

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerAbsorption (remainder)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueCount (restrict restrict_at)
open Slots (radix size firstVacant space value valAt state first_zero_of_scalar closed_of_first_zero)
open ResiduePivot (scaled)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem off_line (C E U F L W : PTm 2)
    (G H A N m s b y K w f z R x g a t : PTm n) {q ρ d k : PTm n}
    (hp : Γ ⊢[PRAAx] prime q) (hd : Γ ⊢[PRAAx] le one d)
    (hρ : Γ ⊢[PRAAx] le one ρ) :
    let S := programs C E U F L G H A N m s b y K w k q ρ f d z R x
    let i := S.selected U G H A N m s b y
    let j := firstVacant (radix (pw q ρ)) f i
    let u := space q d z
    (Γ ⊢[PRAAx] value C E q d zero zero j u one one ≐ zero) →
    (Γ ⊢[PRAAx] valAt E q d g j u one ≐ scaled q d (valAt E q d zero j u one) a) →
    (Γ ⊢[PRAAx] inst2 (restrict W (remainder S.closed)) g (pairT t S.testArg) ≐ zero) := by
  intro S i j u iso line
  have hit := first_zero_of_scalar (le_trans Common.one_le_two hp.andE₁) iso line
  have drop := closed_of_first_zero hp hd hρ hit (pw q ρ) (Listing.data R N x)
  exact (restrict_at W (remainder S.closed) g t S.testArg).eqTrans
    ((congrMul drop (.eqRefl _)).eqTrans (zero_mul _))

#print axioms off_line

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.OrbitTests
