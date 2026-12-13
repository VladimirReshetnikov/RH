import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleRaw
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJoinGreedy
import IPRADerivations.Analysis.Polynomials.RootFinding.Characteristic.GaussianCharacteristicDeterminantRootReceiver

/-! Supply the rank and characteristic root cap in the cutoff
eleven interface directly from the fixed corrected determinant.
The requested ceiling precision is arbitrary. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalTraceGram (Data)
open GaussianCharacteristicDeterminantRootReceiver (root_product_bounds_of_determinant)
open GaussianCharacteristicDeterminantProduct (rootProductBounds)
open GaussianRationalReciprocal (bound_congr)
open RationalMonicScalarNorm (embeddedMatrix norm_embedding)
open TerminalCompletionCeilingLogarithm (paid_ceiling_logarithm_order)
open TerminalCompletionExponential (completionExponent)
open TerminalCrossCeiling (numerator denominator)
open TerminalGramProducer (Rates)
open TerminalJoinCeiling (scalarFullRank archimedeanRootCap)
open TerminalJoinPayments (ceilingAllowance ceiling_paid)

variable {Γ : List (Fm PTm 1)}

variable (f : TerminalCorrectedGram.Data 1) (r : PTm 1) (z : Rates)

def withinCeiling (D k p : PTm 1) (a e : ZT 1) :=
  let u := completionExponent k r a e
  le (z.numerator f.columnCount r * denominator D p u)
    (numerator D p u * z.denominator f.columnCount r)

theorem scalar_rank (h : Γ ⊢[PRAAx] f.full r) :
    Γ ⊢[PRAAx] scalarFullRank f.F (f.H r) f.degree := h

theorem root_cap (D k p : PTm 1) (a e : ZT 1)
    (hm : Γ ⊢[PRAAx] le one f.degree) (hd : Γ ⊢[PRAAx] le one D)
    (pos : Γ ⊢[PRAAx] z.positive) (n : Γ ⊢[PRAAx] f.norms r z)
    (pay : Γ ⊢[PRAAx] withinCeiling f r z D k p a e) :
    Γ ⊢[PRAAx] archimedeanRootCap f.F (f.H r) f.degree one D k r p a e := by
  let v := completionExponent k r a e
  have hv : Γ ⊢[PRAAx] le one (denominator D p v) :=
    (paid_ceiling_logarithm_order D (ceilingAllowance D k r p a e) p v hd
      (ceiling_paid D k r p a e)).andE₁.andE₂
  have cap := f.separate r (numerator D p v) (denominator D p v)
    (z.gramNum f.columnCount r) (z.gramDen f.columnCount r)
    z.gammaNum z.gammaDen z.volumeNum z.volumeDen hm hv (z.gram_positive _ _ pos)
    pos.andE₂.andE₂.andE₁ pos.andE₂.andE₂.andE₂ n.andE₁ n.andE₂.andE₁ n.andE₂.andE₂ pay
  exact root_product_bounds_of_determinant _ _ _ _ hm (pw_one_le hv f.degree)
    (bound_congr (norm_embedding f.F (f.H r) f.degree) (.eqRefl _) (.eqRefl _) cap)

#print axioms scalar_rank
#print axioms root_cap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
