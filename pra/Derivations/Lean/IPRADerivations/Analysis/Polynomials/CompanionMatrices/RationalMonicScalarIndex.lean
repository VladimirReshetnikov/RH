import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicActionNorm
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicScalarAction

/-! # The norm index of a constant coordinate change

Padding a rational matrix to a polynomial matrix preserves the
scalar action. Its norm has valuation equal to the field degree
times the valuation of the original determinant. -/

set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalMonicRepresentation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianScalarDiagonalDeterminant (diagonal_det)
open RationalArgmin (rationalEq)
open RationalConstantMatrix (padded)
open RationalGaussianEmbedding (embed_eq_iff)
open RationalMonicAction (padded_action)
open RationalMonicScalarNorm (norm)
open RationalPrimeValuation (nonzero value value_power congr_value)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalScalarPowerGaussianEmbedding (power power_embedding)
open RationalScalarRows (rows scalar ready shaped)
open RationalSquareComposition (det_same)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def index (F m A k d : PTm n) := norm (rows F m) (scalar F m (padded A k d) k d) m

theorem index_eq (F m A k d : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] rationalEq (index F m A k d) (power (determinant A k) m) := by
  have h := norm_action (rows F m) (scalar F m (padded A k d) k d) m hm
    (shaped _ _) (ready _ _ _ _ _ hm).andE₂.andE₂
  have e := det_same (padded_action F m A k d hm)
  exact (embed_eq_iff _ _).iffMp (h.eqTrans (e.eqTrans
    ((diagonal_det _ _ _ (le_refl m)).eqTrans (power_embedding _ _).eqSymm)))

theorem index_value (p F m A k d : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hn : Γ ⊢[PRAAx] nonzero (determinant A k)) :
    Γ ⊢[PRAAx] nonzero (index F m A k d) ⋏
      ZT.eq (value p (index F m A k d)) (ZT.ofNat m*value p (determinant A k)) := by
  have t := value_power p _ m hp hn
  have u := congr_value p _ _ hp t.andE₁ (index_eq F m A k d hm)
  exact .andI u.andE₁ (ZT.derive ((ZT.toZ_eq u.andE₂).trans (ZT.toZ_eq t.andE₂)))

#print axioms index_eq
#print axioms index_value

end LeanProofs.IPRA.Analysis.RationalMonicRepresentation
