import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicPairedIndex
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexNormTwistPlaces
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMixedLocal

/-! # Obtain the twisted norm gain from the selected graph

Use the same rational change of basis on both selected blocks.
The monic determinant identity includes the two auxiliary scalars
and the twisted volume. The only remaining local size bound on
the coordinate change is the graph divisor bound. -/

set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexNorm

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Valuation (val)
open GaussianRationalRowIndependence (transpose)
open RationalConstantMatrix (padded)
open RationalGraphColumns (S divisor)
open RationalMonicRepresentation (graph_cost)
open RationalMonicScalarNorm (norm)
open RationalPrimeValuation (nonzero)
open TerminalCorrectedGram (Data)
open TerminalCrossScalar (ready)
open TerminalIndexSplit (identity changed scalar)
open TerminalIndexStack (comparisons graphTests mixed_identity mixed_pair mixed)

variable {n : ℕ} {Γ : List (Fm PTm n)} (a : Data n)

theorem gain_of_graph (p k c W L d T U : PTm n) (w : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one a.degree)
    (hk : Γ ⊢[PRAAx] le k a.columnCount) (hn : Γ ⊢[PRAAx] nonzero (a.q k))
    (price : Γ ⊢[PRAAx] le (val p (divisor W L k)) c)
    (cols : Γ ⊢[PRAAx] TerminalWeightedPrice.pair p (scalar p (-w)) k a.modulus a.degree
      T U a.rowCount a.columnCount a.entryDegree)
    (e : let B := S W L k
         Γ ⊢[PRAAx] identity a k T U (padded (transpose B k k) k d) d (padded B k d) d) :
    Γ ⊢[PRAAx] gain a p k c w := by
  let Y := (changed a T U).D
  have cost := graph_cost p a.modulus a.degree W L k d (a.H k) Y c hp hm
    (a.input_at k hm).andE₂.andE₂ (ready _ _ _ _ _ hm).andE₂.andE₂ hn price e
  have y := TerminalWeightedPrice.price p a.degree (k+k) (norm a.F Y a.degree) (-w) hp
    cost.andE₁ (TerminalWeightedPrice.integral _ _ _ _ _ _ _ _ _ _ hp hm hk cols)
  have bound : Γ ⊢[PRAAx] zle (RationalPrimeValuation.value p (norm a.F Y a.degree))
      (RationalPrimeValuation.value p (a.q k) + ZT.ofNat (a.degree*(two*c))) := cost.andE₂
  unfold gain
  ipra_zle zsl y + zsl bound

theorem gain_of_mixed (p k c W L d A B X Y : PTm n) (w : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one a.degree)
    (hk : Γ ⊢[PRAAx] le k a.columnCount) (hn : Γ ⊢[PRAAx] nonzero (a.q k))
    (hw : Γ ⊢[PRAAx] a.entryDegree ≐ d+d)
    (price : Γ ⊢[PRAAx] le (val p (divisor W L k)) c)
    (cmp : Γ ⊢[PRAAx] comparisons a d A B X Y)
    (cols : Γ ⊢[PRAAx] graphTests a p (scalar p (-w)) W L k d A B X Y) :
    Γ ⊢[PRAAx] gain a p k c w := by
  have f := mixed_identity a k d A B (S W L k) X Y hm hk hw cmp.andE₁ cmp.andE₂
  have t := mixed_pair a p _ W L k d A B X Y hp hk hw cols
  exact gain_of_graph a p k c W L d _ _ w hp hm hk hn price t f

#print axioms gain_of_graph
#print axioms gain_of_mixed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexNorm
