import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCoprimeResidue
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDeterminantTransfer
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSquarePerturbation
import IPRADerivations.DiophantineNumberTheory.CoprimePerturbation

/-! # Preserving a coprime factor of the determinant

For t ≥ 2 a square perturbation B = L + t² Z preserves the exact
factor t of |det L|. The integral multiplier H in L H = u B is
congruent to u I modulo t, so its determinant is coprime to t.
This forces B to have nonzero determinant as well. -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.Analysis.RationalSquarePerturbation

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.CoprimeFactor (good)
open LeanProofs.IPRA.DiophantineNumberTheory.CoprimePerturbation (good_of_two)
open RationalBlockTriangular (matAdd)
open RationalCoprimeResidue (coprime_scalar)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalDeterminantTransfer (weight_product)
open RationalIntegralAdjugate (weight integral)
open RationalIntegralBlocks (integer_mul)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra (matEq matEq_refl)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L B Z m t u : PTm n}

theorem retain (il : Γ ⊢[PRAAx] integerMatrix L m)
    (ib : Γ ⊢[PRAAx] integerMatrix B m) (iz : Γ ⊢[PRAAx] integerMatrix Z m)
    (hm : Γ ⊢[PRAAx] le one m) (ht : Γ ⊢[PRAAx] le two t) (hu : Γ ⊢[PRAAx] le one u)
    (det : Γ ⊢[PRAAx] weight L m ≐ t*u) (cop : Γ ⊢[PRAAx] gcd t u ≐ one)
    (shift : Γ ⊢[PRAAx] matEq B (matAdd L (scaleMat (natCode (t*t)) Z m m) m m) m m) :
    Γ ⊢[PRAAx] good t (weight B m) := by
  have pos := le_trans Common.one_le_two ht
  have nz : Γ ⊢[PRAAx] nonzero (determinant L m) :=
    le_congr (.eqRefl _) det.eqSymm (Common.one_le_mul _ _ pos hu)
  let H := multiplier L Z m t u
  have ih := integer t u il iz nz
  have unit := coprime_scalar pos ih (integer_mul (integral il nz) iz) cop (matEq_refl H m m)
  have eq := weight_product il ib ih (relation il pos hu det shift)
  exact good_of_two ht hu hm cop ((congrMul det.eqSymm (.eqRefl (weight H m))).eqTrans eq) unit

#print axioms retain

end LeanProofs.IPRA.Analysis.RationalSquarePerturbation
