import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexTables
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalWeightedIteration

/-! The effective index is a multiple of the full power. If the
unpowered inverse determinant already meets the per-step bound,
the paid coefficient test follows for every outer exponent. -/

set_option autoImplicit false
set_option maxHeartbeats 490000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialMonicCompanion (rowShape)
open Primes (prime)
open RationalGaussianEmbedding (scalarOne)
open RationalPrimeValuation (ratio)
open RationalScalarPowerGaussianEmbedding (power)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalIndexEffective (request)
open TerminalLocalRemainder (iterate)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalWeightedCompanion (rows subst_rows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem ratio_power (p a j : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] power (ratio p a zero) j ≐ ratio p (j*a) zero := by
  refine (RationalRatioPowers.raise_ratio p a zero j hp).eqTrans ?_
  ipra_rw [mul_zero j]

theorem static (s : SourceData) (P τ h : PTm 1) (p x F U m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hu : Γ ⊢[PRAAx] rowShape U m zero)
    (f : Γ ⊢[PRAAx] TerminalLocalCompanion.rows p F m)
    (a : Γ ⊢[PRAAx] rows p (ratio p (request s one τ h p x) zero) U m) :
    Γ ⊢[PRAAx] rows p (ratio p (request s P τ h p x) zero) (iterate F U m scalarOne (scalarAt P x)) m := by
  have d := weighted_iteration p F U m (request s one τ h p x) zero (scalarAt P x)
    hp hm len hf hu f a
  have eq : Γ ⊢[PRAAx] scalarAt P x*request s one τ h p x ≐ request s P τ h p x := by
    have oneAt : scalarAt one x = one := by simp only [scalarAt,one,PTm.subst_succ,PTm.subst_zero]
    dsimp only [request]
    rw [oneAt]
    ipra_ring
  ipra_rw [mul_zero (scalarAt P x),eq] at d using [subst_rows]
  exact d

#print axioms ratio_power
#print axioms static

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
