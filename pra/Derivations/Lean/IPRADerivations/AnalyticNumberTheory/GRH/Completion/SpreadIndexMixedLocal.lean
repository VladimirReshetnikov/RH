import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexGraphLocal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMixedIdentity
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMixedColumns

/-! # A local test with one graph and two scalar corrections

Use the same graph on both selected blocks. Only the maps from
graph coordinates to the coefficient slices may differ. The
auxiliary tests concern the individual scalar products. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 9800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalGraphColumns (S divisor sliceMaps)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalCorrectedGram (Data)
open TerminalIndexedCompanion (unit)
open TerminalIndexSplit (scalar paired graphPrice graph_local)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalStandardBasis (localAt)
open TerminalWeightedPair (atInput)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The two coefficient maps may vary independently with the prime. -/
def columnTests (a : Data n) (p q W L k d A B X Y E F : PTm n) :=
  TerminalLocalCoefficient.coefficients p a.modulus a.degree ⋏
  sliceMaps p q A E W a.rowCount L k d ⋏ sliceMaps p q B F W a.rowCount L k d ⋏
  auxiliary p A X a.rowCount k a.columnCount d ⋏ auxiliary p B Y a.rowCount k a.columnCount d

theorem mixed_pair (a : Data n) (p q W L k d A B X Y E F : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le k a.columnCount)
    (hw : Γ ⊢[PRAAx] a.entryDegree ≐ d+d)
    (cols : Γ ⊢[PRAAx] columnTests a p q W L k d A B X Y E F) :
    Γ ⊢[PRAAx] TerminalWeightedPrice.pair p q k a.modulus a.degree
      (mixed A (S W L k) X a.rowCount k a.columnCount d)
      (mixed B (S W L k) Y a.rowCount k a.columnCount d) a.rowCount a.columnCount a.entryDegree := by
  unfold columnTests at cols
  ipra_rcases cols as ⟨field,left,right,auxL,auxR⟩
  refine .andI field ?_
  ipra_rw [hw] using [TerminalWeightedGram.subst_columns]
  exact .andI (mixed_columns hp hk left auxL) (mixed_columns hp hk right auxR)

def comparisons (a : Data n) (d A B X Y : PTm n) :=
  paired a.F (twisted a A B d).D a.D a.Z a.degree ⋏
  paired a.F a.G (residue a.modulus a.degree X d) (residue a.modulus a.degree Y d) a.degree

variable (s : SourceData) (P τ h r : PTm 1) (G V : PTm 2) (a : Data 1)

theorem mixed_at_prime (p x W L d A B X Y E F : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hk : Γ ⊢[PRAAx] le (scalarAt r x) (scalarAt a.columnCount x))
    (hw : Γ ⊢[PRAAx] scalarAt a.entryDegree x ≐ d+d)
    (price : Γ ⊢[PRAAx] graphPrice s τ h (divisor W L (scalarAt r x)) x)
    (cmp : Γ ⊢[PRAAx] comparisons (atInput a x) d A B X Y)
    (cols : Γ ⊢[PRAAx] columnTests (atInput a x) p (scalar p (-s.rounded.val p x))
      W L (scalarAt r x) d A B X Y E F) :
    Γ ⊢[PRAAx] localAt s P τ h r (a.auxiliary r) (ZB.ofNat G) (ZB.ofNat V)
      (a.A r) a.degree p x (unit (scalarAt a.degree x)) := by
  let k := scalarAt r x
  have f := mixed_identity (atInput a x) k d A B (S W L k) X Y hm hk hw cmp.andE₁ cmp.andE₂
  have c := mixed_pair (atInput a x) p _ W L k d A B X Y E F hp hk hw cols
  exact graph_local s P τ h r G V a p x W L d _ _ hp hm hk price c f

#print axioms mixed_pair
#print axioms mixed_at_prime

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack
