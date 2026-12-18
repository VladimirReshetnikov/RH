import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalQuotientInputs
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexThetaRatios
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleRatioTests

/-! # Signed auxiliary cost from the scalar ratio

The two auxiliary weight valuations occur with negative sign.
The numerator therefore has to cover their sum and the local
denominator cost. The input lists can have unreduced rational codes. -/

set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack.ThetaCosts

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open Primes (prime)
open RationalGaussianEmbedding (scalarOne)
open RationalMonicQuotient (cost_bound)
open RationalMonicScalarNorm (norm multiplicationMatrix)
open RationalPrimeValuation (nonzero value)
open RationalPrimeValuationOrder (zle_add zle_refl zle_trans)
open RationalWeightedLocal (coefficients)
open TerminalCrossScalar (rows shaped)
open TerminalLatticeCyclic (normalized)
open TerminalLatticeSample (liveRatio ratioPrice)
open TerminalQuotientDomain (domain)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p w F A B m : PTm n} (u : ThetaCosts n)

def gammaBudget (p w F B m : PTm n) :=
  let R := rows F m
  let D := rows (normalized B m) m
  let available := -(value p u.left.extra + value p u.right.extra)
  zle (value p w + value p (RationalMonicQuotient.cost p R D m)) available ⋎
  zle (value p w + value p (norm R D m)) available

theorem gamma_price (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hl : Γ ⊢[PRAAx] nonzero u.left.extra) (hr : Γ ⊢[PRAAx] nonzero u.right.extra)
    (hw : Γ ⊢[PRAAx] nonzero w)
    (field : Γ ⊢[PRAAx] domain (rows F m) m)
    (f : Γ ⊢[PRAAx] RationalIntegralBuffers.coefficients p F m)
    (live : Γ ⊢[PRAAx] liveRatio (rows (normalized A m) m) (rows (normalized B m) m) m)
    (num : Γ ⊢[PRAAx] coefficients p w A m)
    (den : Γ ⊢[PRAAx] coefficients p scalarOne B m)
    (budget : Γ ⊢[PRAAx] u.gammaBudget p w F B m) :
    Γ ⊢[PRAAx] ratioPrice p u.gamma F (rows (normalized A m) m) (rows (normalized B m) m) m := by
  let D := rows (normalized B m) m
  have b := RationalIntegralCompanion.normalized_rows den
  unfold liveRatio at live
  ipra_rcases live as ⟨sa,sb,_,nz⟩
  have hf := shaped (Γ := Γ) F m
  have reg := TerminalQuotientDomain.full (rows F m) D m hm (sequence_length _ _ _) hf sb field nz
  have det := RationalDeterminantAction.det_nonzero (A := multiplicationMatrix (rows F m) D m) (m := m) reg
  have c := cost_bound hp hm hf sb (RationalMonicBasisTest.field _ _ _ f) b det
  refine .andI sa (.andI sb (.andI nz (.andI b (.orI₂
    (RationalWeightedCompanion.reciprocal_pair hp hl hr c.andE₁ hw num ?_)))))
  dsimp only [gammaBudget] at budget
  ipra_cases budget as [exactCost,normCost] with [c]
  · exact exactCost
  · exact zle_trans (zle_add (zle_refl _) c.andE₂) normCost

#print axioms gamma_price

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack.ThetaCosts
