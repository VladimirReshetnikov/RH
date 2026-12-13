import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearJetSeries

/-! Move the finite pullback through the exponential by the matrix
adjoint identity. Its columns now involve only the powers W times A^h. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalJetChain (first adjoint pulls pushes)
open RationalFiniteFubini (subst_column)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def kernelWeights (d U K L : PTm 1) : PTm 2 :=
  let x := var 1
  pullbackEntry (inst1 d x) (inst1 U x) (inst1 K x) (inst1 L x) (var 0)

def orderPullback (R : PTm 2) (W A N J : PTm 1) : PTm 2 :=
  RationalFiniteFubini.column (first R (seriesMatrix W A N)) (var 0) (inst1 J (var 1)) (var 1)

theorem order_pullback_at (R : PTm 2) (W A N J : PTm 1) (h y : PTm n) :
    inst2 (orderPullback R W A N J) h y =
      RationalFiniteFubini.column (first R (seriesMatrix W A N)) h (inst1 J y) y := by
  simp only [orderPullback,inst2,subst_column,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]

theorem series_expansion (R : PTm 2) (p D I W A N r H J : PTm 1) (y : PTm n) :
    Γ ⊢[PRAAx] TerminalJetChain.pairing R (seriesCoefficients p D I W A N r H) (inst1 J y) y ≐
      TerminalJetChain.pairing (orderPullback R W A N J) (seriesOrders p D I r) (inst1 H y) y := by
  refine adjoint R (seriesOrders p D I r) (seriesMatrix W A N) _ _ _ _ _ ?_ ?_
  · unfold pulls
    ipra_enter [_hj] using [subst_inst1]
    exact series_row _ _ _ _ _ _ _ _ _ _
  · unfold pushes
    ipra_enter [_hh] using [subst_inst1]
    rw [order_pullback_at]
    exact .eqRefl _

def directionWeights (Y G C m Q N d i : PTm 1) : PTm 2 :=
  let U := volume Q N m
  kernelWeights d U (directionKernel Y G C m Q N (succ d) i) (d * pw (succ d) U)

theorem source_series_expansion {Δ : List (Fm PTm 1)}
    (Y G C m Q N d i p D I W A B r H J : PTm 1) :
    let R := directionWeights Y G C m Q N d i
    Δ ⊢[PRAAx] sourcePullback Y G C m Q N d i (seriesCoefficients p D I W A B r H) J ≐
      TerminalJetChain.pairing (orderPullback R W A B J) (seriesOrders p D I r) H (var 0) := by
  intro R
  have e := series_expansion (Γ := Δ) R p D I W A B r H J (var 0 : PTm 1)
  simp only [slot_inst] at e
  exact e

#print axioms order_pullback_at
#print axioms series_expansion
#print axioms source_series_expansion

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
