import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRectQuotient
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCoprimeResidue
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCosetVolume

/-! # A missing residue for a singular matrix

If p divides the determinant of B, the product BU cannot have
the residue key of the identity for any integral matrix U. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime not_dvd_one_of_prime)
open RationalCoprimeResidue (prime_multiple unit_of_congruence)
open RationalCosetCode (weight_id weight_mul)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect integer_identity integer_mul integral_of_integer)
open RationalLocalModuleLength (peDivRect_congr_matEq)
open RationalMatrixAlgebra (identityMat matMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p B U d : PTm n}

theorem no_identity_key (hp : Γ ⊢[PRAAx] prime p)
    (ib : Γ ⊢[PRAAx] integerRect B d d) (iu : Γ ⊢[PRAAx] integerRect U d d)
    (div : Γ ⊢[PRAAx] dvd p (weight B d)) :
    Γ ⊢[PRAAx] neg (rectKey (matMul B U d d d) d d p ≐ rectKey (identityMat d) d d p) := by
  unfold neg
  ipra_enter [hit] with [hp,ib,iu,div]
  have prod := integer_mul ib iu
  have q := rectKey_quotient (le_trans Common.one_le_two hp.andE₁) prod (integer_identity d) hit
  have near := peDivRect_congr_matEq hp q.andE₂ (prime_multiple hp (dvd_refl p) q.andE₁)
  have unit := unit_of_congruence hp (integral_of_integer hp prod)
    (integral_of_integer hp (integer_identity d))
    (.impI ((not_dvd_one_of_prime hp).wk.impE (dvd_congr (weight_id d) .hyp0))) near
  exact unit.impE (dvd_congr (weight_mul ib iu) (dvd_mul_all _ div))

#print axioms no_identity_key

end LeanProofs.IPRA.Analysis.RationalLatticeBox
