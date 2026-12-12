import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftScaledPrice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftDiagram
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftQuotedRows

/-! The exact diagram at a common denominator pays the uniform
comparison outside the two response binders. Source and restriction
rates use their own signed exponent ceilings, each charged once. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 6700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftDiagram

open_ipra exports
open LeanProofs.IPRA.Analysis
open TerminalLiftKernel (Program)
open TerminalLiftKernel.Program (allowance within)
open TerminalLiftScaledRows (input body enough pay)
open TerminalRateBudget (scale scale_positive)
open TerminalRateCeiling (top bottom paid)
open TerminalRestrictedMass (size)
open TerminalRestrictedMassPrice (mass)
open TerminalRestrictedMetric (energy)
open TerminalRestrictedPayment (limit)
open RationalArgmin (rationalLE)

variable {Γ : List (Fm PTm 1)}

def rates := ZB.ofNat (body terms)

def covered (k W J D R : PTm 1) (i a z : ZT 1) :=
  enough k W J D R (i+ZT.ofNat one) (a+ZT.ofNat one) z

theorem sufficient (k W J D y R : PTm 1) (i a z : ZT 1)
    (hd : Γ ⊢[PRAAx] le one D)
    (hr : Γ ⊢[PRAAx] ap2 (sumF terms) k y ≐ R)
    (h : Γ ⊢[PRAAx] covered k W J D R i a z) :
    Γ ⊢[PRAAx] within rates (input W J D y) J k W (i+ZT.ofNat one) (a+ZT.ofNat one) z := by
  refine pay terms _ _ _ _ _ _ _ _ hd ?_
  ipra_rw [hr] using [enough]
  exact h

def observed (s : Program) (F U m l b N G X y k B c d W J D : PTm 1) (i a : ZT 1) :=
  (s.withRates rates).observations F U m l b N G X (top J i) (bottom J i)
    (pairT J (input W J D y)) k B (top J a) (bottom J a) c d W

theorem chain (s : Program) (F U m l b N G X y k B c d W D R H u Y : PTm 1) (i a C : ZT 1)
    (hh : Γ ⊢[PRAAx] le one H) (hd : Γ ⊢[PRAAx] le one D)
    (hr : Γ ⊢[PRAAx] ap2 (sumF terms) k y ≐ R)
    (h : Γ ⊢[PRAAx] covered k W (scale H u) D R i a (allowance H u Y C))
    (obs : Γ ⊢[PRAAx] observed s F U m l b N G X y k B c d W (scale H u) D i a)
    (hw : Γ ⊢[PRAAx] rationalLE (size U m l X) (mass H u Y)) :
    Γ ⊢[PRAAx] energy F U m l b N G X (limit H u C) := by
  let J := scale H u
  have hj := scale_positive H u hh
  have approved := sufficient k W J D y R i a _ hd hr h
  have rows := s.rows_quoted rates F U m l b N G X (top J i) (bottom J i) (input W J D y) k B
    (top J a) (bottom J a) c d W J _ _ _ hj (paid J i hj) (paid J a hj) approved obs
  exact (s.withRates rates).chain F U m l b N G X (top J i) (bottom J i) (pairT J (input W J D y))
    k B (top J a) (bottom J a) c d H u Y C hh hw rows

#print axioms sufficient
#print axioms chain

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftDiagram
