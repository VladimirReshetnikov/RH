import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalQuotientBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexThetaRatios
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleRatioTests
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalWeightedPrice

/-! # Pay for a ratio of crossed Gram determinants

If the first r columns on both sides of the numerator have weight w,
their contribution is 2r times its signed valuation. The denominator
can be charged by its final invariant factor or, more conservatively,
by the valuation of its norm. Only its two input tables have to be
integral. -/

set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open Primes (prime)
open RationalMonicQuotient (cost_bound)
open RationalMonicScalarNorm (norm multiplicationMatrix)
open RationalPrimeValuation (nonzero value)
open RationalWeightedCompanion (power_cost)
open TerminalCorrectedGram (Data)
open TerminalIndexSplit (changed)
open TerminalQuotientDomain (domain)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q r w : PTm n}

def gramBudget (p q w r F B m : PTm n) :=
  let charge := ZT.ofNat (r+r) * value p w
  zle (charge + value p (RationalMonicQuotient.cost p F B m)) (value p q) ⋎
  zle (charge + value p (norm F B m)) (value p q)

theorem price_of_gram_columns (f : Data n) (P Q T U : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one f.degree)
    (hr : Γ ⊢[PRAAx] le r f.columnCount)
    (hw : Γ ⊢[PRAAx] nonzero w) (hq : Γ ⊢[PRAAx] nonzero q)
    (field : Γ ⊢[PRAAx] domain f.F f.degree)
    (live : Γ ⊢[PRAAx] liveRatio (changed f P Q).D (changed f T U).D f.degree)
    (num : Γ ⊢[PRAAx] TerminalWeightedPrice.pair p w r f.modulus f.degree P Q f.rowCount f.columnCount f.entryDegree)
    (left : Γ ⊢[PRAAx] TerminalLocalGram.matrix p T f.rowCount f.columnCount f.entryDegree)
    (right : Γ ⊢[PRAAx] TerminalLocalGram.matrix p U f.rowCount f.columnCount f.entryDegree)
    (budget : Γ ⊢[PRAAx] gramBudget p q w r f.F (changed f T U).D f.degree) :
    Γ ⊢[PRAAx] ratioPrice p q f.modulus (changed f P Q).D (changed f T U).D f.degree := by
  let B := (changed f T U).D
  let m := f.degree
  have a := TerminalWeightedPrice.reduced _ _ _ _ _ _ _ _ _ _ hp hm hr num
  have b := TerminalLocalPair.neutral _ _ _ _ _ _ _ _ hp hm num.andE₁ left right
  unfold liveRatio at live
  ipra_rcases live as ⟨sa,sb,_,nz⟩
  have hf := TerminalCrossScalar.shaped (Γ := Γ) f.modulus m
  have reg := TerminalQuotientDomain.full f.F B m hm (sequence_length _ _ _) hf sb field nz
  have det := RationalDeterminantAction.det_nonzero (A := multiplicationMatrix f.F B m) (m := m) reg
  have cost := cost_bound hp hm hf sb (RationalMonicBasisTest.field _ _ _ num.andE₁) b det
  refine .andI sa (.andI sb (.andI nz (.andI b (.orI₂ (power_cost hp hw cost.andE₁ hq a ?_)))))
  dsimp only [gramBudget] at budget
  ipra_cases budget as [exactCost,normCost] with [cost]
  · exact exactCost
  · exact RationalPrimeValuationOrder.zle_trans
      (RationalPrimeValuationOrder.zle_add (RationalPrimeValuationOrder.zle_refl _) cost.andE₂)
      normCost

#print axioms price_of_gram_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
