import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossReduced
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossReserve

/-! Adaptive precision for the rational pair determinant bound. The
power reduction can request its own residual denominator after the
pair and the exponential budgets have been chosen. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCrossPair.Data

open_ipra
open LeanProofs.IPRA.Analysis
open RationalGaussianEmbedding (embed)
open RationalIntegerNormalization (normalize)
open RationalMonicExactEmbeddingCap (residualNumerator actual_root_rows)
open TerminalCrossPairBounds (prices inspected)
open TerminalCrossReduced (table at_roots)

variable {Γ : List (Fm PTm 1)} (a : Data)

theorem at_reduction (r : PTm 1) (b : ZT 1) (p A B C D L s : PTm 1)
    (hr : Γ ⊢[PRAAx] le one r) (guards : Γ ⊢[PRAAx] (a.model.norm.ceiling r b).guards)
    (tested : Γ ⊢[PRAAx] a.tests) (hh : Γ ⊢[PRAAx] le one a.h)
    (hrk : Γ ⊢[PRAAx] le r a.k) (hs : Γ ⊢[PRAAx] le one s) (hL : Γ ⊢[PRAAx] le one L)
    (test : Γ ⊢[PRAAx] prices a.h a.k r p (embed (normalize (a.selected r b) a.denominator))
      (embed (normalize a.e a.denominator)) A B C D)
    (left : Γ ⊢[PRAAx] table a.P a.d a.h a.model.norm.F a.degree a.radius
      (residualNumerator a.model.norm.F a.degree) L s a.k r A B C D)
    (right : Γ ⊢[PRAAx] table a.Q a.d a.h a.model.norm.F a.degree a.radius
      (residualNumerator a.model.norm.F a.degree) L s a.k r A B C D) :
    Γ ⊢[PRAAx] (a.model.norm.ceiling r b).nonzero ⋏ (a.model.norm.ceiling r b).determinant := by
  have paid := a.paid r b L (le_trans hr hrk)
  have roots := actual_root_rows a.model.norm.F a.degree (a.denominatorAt r b L)
    guards.andE₁ (le_trans hL paid)
  have points := at_roots a.P a.Q a.d a.h a.model.norm.F a.degree a.radius
    (residualNumerator a.model.norm.F a.degree) L s a.k r A B C D (a.samplesAt r b L)
    (a.denominatorAt r b L) guards.andE₁ hs test.andE₁ test.andE₂.andE₁ hL paid roots left right
  have rows := inspected a.P a.Q a.d a.h a.k r (a.samplesAt r b L)
    a.degree a.denominator p A B C D (a.selected r b) a.e test points
  exact a.model.at_price (a.witnessAt r b L) r b hr guards tested
    (a.reserved r b p L hh hrk rows)

#print axioms at_reduction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCrossPair.Data
