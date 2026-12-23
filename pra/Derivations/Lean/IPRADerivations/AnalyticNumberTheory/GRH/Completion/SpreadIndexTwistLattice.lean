import IPRADerivations.Analysis.LinearAlgebra.Local.RationalScaledLattice
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicPairedIndex
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexNormTwist
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMixedLocal

/-! # Twisted norm gain from a single local lattice

The graph acts on both selected blocks. The two auxiliary factors
are included in the mixed columns. Only the resulting determinant
action, scaled once for each selected column on each side, needs
to preserve a full local lattice.
-/

set_option autoImplicit false
set_option maxHeartbeats 990000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexNorm

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open RationalGraphColumns (S divisor)
open RationalLocalLattice (scaledLattice scaled_lattice_floor)
open RationalMonicRepresentation (graph_cost)
open RationalMonicScalarNorm (multiplicationMatrix norm)
open RationalPrimeValuation (nonzero value)
open TerminalCorrectedGram (Data)
open TerminalCrossScalar (ready)
open TerminalIndexSplit (changed)
open TerminalIndexStack (comparisons mixed_identity mixed)

variable {n : ℕ} {Γ : List (Fm PTm n)} (a : Data n)

/-- Multiplication by the changed determinant, in the fixed field.
The auxiliary factors appear once per auxiliary column. -/
def mixedAction (k W L d A B X Y : PTm n) :=
  let stack := fun (T Z : PTm n) => mixed T (S W L k) Z a.rowCount k a.columnCount d
  let H := (changed a (stack A X) (stack B Y)).D
  multiplicationMatrix a.F H a.degree

theorem gain_of_lattice (p k c W L d A B X Y : PTm n) (w : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one a.degree)
    (hk : Γ ⊢[PRAAx] le k a.columnCount) (hn : Γ ⊢[PRAAx] nonzero (a.q k))
    (hw : Γ ⊢[PRAAx] a.entryDegree ≐ d+d)
    (price : Γ ⊢[PRAAx] le (val p (divisor W L k)) c)
    (cmp : Γ ⊢[PRAAx] comparisons a d A B X Y)
    (stable : Γ ⊢[PRAAx] scaledLattice p (mixedAction a k W L d A B X Y)
      a.degree (ZT.ofNat (two*k)*w)) :
    Γ ⊢[PRAAx] gain a p k c w := by
  let stack := fun (T Z : PTm n) => mixed T (S W L k) Z a.rowCount k a.columnCount d
  let H := (changed a (stack A X) (stack B Y)).D
  have e := mixed_identity a k d A B (S W L k) X Y hm hk hw cmp.andE₁ cmp.andE₂
  have cost := graph_cost p a.modulus a.degree W L k d (a.H k) H c hp hm
    (a.input_at k hm).andE₂.andE₂ (ready _ _ _ _ _ hm).andE₂.andE₂ hn price e
  have lo : Γ ⊢[PRAAx] zle (ZT.ofNat a.degree*(ZT.ofNat (two*k)*w))
      (value p (norm a.F H a.degree)) :=
    scaled_lattice_floor p (multiplicationMatrix a.F H a.degree) a.degree
      (ZT.ofNat (two*k)*w) hp cost.andE₁ stable
  have hi : Γ ⊢[PRAAx] zle (value p (norm a.F H a.degree))
      (value p (a.q k) + ZT.ofNat (a.degree*(two*c))) := cost.andE₂
  unfold gain
  ipra_zle zsl lo + zsl hi

#print axioms gain_of_lattice

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexNorm
