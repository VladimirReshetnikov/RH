import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexScalarQuote

/-! # Exact scalar margins for two nonzero rational corrections

Allow either signed logarithmic price to be positive. A constant
quotient has the same value on every label, so its absolute
numerator and denominator give the exact intermediate radius. -/

set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open RationalLogarithmRate (rounded)
open RationalPrimeValuation (nonzero)
open RationalSupMetric (numeratorOf denominatorOf)
open TerminalRateAccount (rates)
open TerminalRateExactFees (Arch)
open TerminalTraceGram (Data)
open private TerminalRateAccount.rounded_fits from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexScalarQuote

variable {Γ : List (Fm PTm 1)}

def signedRadii (b : Margins) (g v : PTm 1) :=
  { b with gammaNum := zabs (numeratorOf g), gammaDen := denominatorOf g
           volumeNum := zabs (numeratorOf v), volumeDen := denominatorOf v }

def signedQuote (a : Arch) (g v D K : PTm 1) :=
  { a with gamma := rounded (zabs (numeratorOf g)) (denominatorOf g) K D
           volume := rounded (zabs (numeratorOf v)) (denominatorOf v) K D }

theorem estimates_of_signed (a : Data 1) (L r : PTm 1) (A : Arch) (b : Margins)
    (u g v D K : PTm 1) (hm : Γ ⊢[PRAAx] le one a.degree)
    (labels : Γ ⊢[PRAAx] constantLabels (compile a L r u).gamma a.degree g ⋏
      constantLabels (compile a L r u).volume a.degree v)
    (hg : Γ ⊢[PRAAx] nonzero g) (hv : Γ ⊢[PRAAx] nonzero v)
    (hd : Γ ⊢[PRAAx] le one D) :
    let price := rates (signedQuote A g v D K) D a.columns
    let radius := signedRadii b g v
    (Γ ⊢[PRAAx] matrixEstimates a L r price radius u) →
      (Γ ⊢[PRAAx] estimates a L r price radius u) := by
  intro price radius mat
  have denG := RationalArgmin.denominator_positive (Γ := Γ) g
  have denV := RationalArgmin.denominator_positive (Γ := Γ) v
  have gamma := exact_rate hm labels.andE₁ denG (RationalRepresentations.represents_self g)
    (TerminalRateAccount.rounded_fits K a.columns hg denG hd)
  have volume := exact_rate hm labels.andE₂ denV (RationalRepresentations.represents_self v)
    (TerminalRateAccount.rounded_fits K a.columns hv denV hd)
  dsimp only [matrixEstimates] at mat
  ipra_rcases mat as ⟨fill,l,s,conj,orig⟩
  exact .andI fill (.andI l (.andI s (.andI conj (.andI orig (.andI gamma volume)))))

#print axioms estimates_of_signed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
