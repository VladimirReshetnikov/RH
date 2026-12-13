import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrincipalResidual

/-! Separate the primes on which a lower bound for the valuation is still
needed. Everywhere else integrality after the correction is sufficient. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open SignedGammaWindowSelection.Grid (scalarAt)
open Products (fact)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalGainPrice (at_variable)
open TerminalOriginalPrimeLoss (smallNonsplit liftMultiplier ordinary_at small_zero_at_cutoff)
open TerminalStandardTail (valid)
open Primes (prime)
open PolynomialBisection (zle_scale_cancel)
open RationalPrimeValuation (value)

variable {Γ : List (Fm PTm 1)}

def residualPrime (z : SourceData) (p : PTm 1) :=
  (smallNonsplit z.twist p z.far ≐ one) ⋏ ordinaryResidue z.lifts p

def reducedAt (z : SourceData) (R : ZB) (A h r c t p Q : PTm 1) :=
  (residualPrime z p ⟶ residualAt z R A h r c t p Q) ⋏
    (neg (residualPrime z p) ⟶ netIntegral z R A h p Q)

private theorem cases_of_residue (m p : PTm 1) :
    Γ ⊢[PRAAx] ordinaryResidue m p ⋎ ((rem (pred p) m ≐ zero) ⋎ (rem (succ p) m ≐ zero)) := by
  ipra_cases (eq_or_ne (rem (pred p) m) zero) as [plus,noPlus]
  · exact .orI₂ (.orI₁ plus)
  ipra_cases (eq_or_ne (rem (succ p) m) zero) as [minus,noMinus] with [noPlus]
  · exact .orI₂ (.orI₂ minus)
  exact .orI₁ (.andI noPlus noMinus)

private theorem outside_of_special (z : SourceData) (p : PTm 1)
    (special : Γ ⊢[PRAAx] (rem (pred p) z.lifts ≐ zero) ⋎ (rem (succ p) z.lifts ≐ zero)) :
    Γ ⊢[PRAAx] neg (residualPrime z p) := by
  ipra_enter [inside] with [special]
  have other := inside.andE₂
  ipra_cases special as [lo,hi] with [other]
  · exact other.andE₁.impE lo
  exact other.andE₂.impE hi

theorem principal_reduced (z : SourceData) (R : ZB) (A h r c t p Q : PTm 1)
    (ok : Γ ⊢[PRAAx] valid z (var 0)) (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] le two z.modulus) (read : Γ ⊢[PRAAx] z.conductor ≐ c*z.modulus)
    (slots : Γ ⊢[PRAAx] le c z.placeCount)
    (ht : Γ ⊢[PRAAx] le one t) (logs : Γ ⊢[PRAAx] le (t*z.baseLogDen) z.baseLogNum)
    (test : Γ ⊢[PRAAx] reducedAt z R A h r c t p Q) :
    Γ ⊢[PRAAx] principalAt z R A h r p Q (var 0) := by
  have support := small_or_zero z p (var 0) ok hp
  simp only [at_variable] at support
  have enough := le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ ht)) logs
  ipra_rcases eq_or_ne (smallNonsplit z.twist p z.far) one as chosen | off with *
  · ipra_rcases cases_of_residue z.lifts p as ordinary | special with *
    · exact residual_at z R A h r c t p Q hp.andE₁ hq read logs chosen ordinary
        (test.andE₁.impE (.andI chosen ordinary))
    exact paid_at z R A h r p Q (absorb_special z p c hp.andE₁ hq read chosen slots enough special)
      (test.andE₂.impE (outside_of_special z p special))
  have outside := test.andE₂.impE (.impI (off.wk.impE Prf.hyp0.andE₁))
  ipra_cases support as [live,vanish] with [off,outside]
  · exact .botE _ (off.impE live)
  refine paid_at z R A h r p Q ?_ outside
  ipra_rw [vanish.andE₁]
  ipra_le!

#print axioms principal_reduced

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
