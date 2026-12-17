import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexGraphUnits

/-! # The power basis at an arbitrary prime

For the graph change the local inverse data disappear after applying
the two determinant tests. The output basis is the unit matrix, even
at a prime where the original action has denominators. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open FactorVector (subst_val)
open GaussianRationalRowIndependence (transpose)
open Primes (prime)
open RationalConstantMatrix (padded)
open RationalGraphColumns (divisor S subst_divisor)
open RationalLocalClearing (valuesAt)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalCorrectedGram (Data)
open TerminalEffectivePrice (subst_request)
open TerminalIndexedCompanion (unit)
open TerminalIndexEffective (request)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalStandardBasis (localAt)
open TerminalWeightedPair (atInput)

variable {n : ℕ} {Γ : List (Fm PTm n)} (s : SourceData) (P τ h r : PTm 1)

def graphPrice (D x : PTm n) :=
  valuesAt D (request s one τ h (var 0) (Syn.shift x))

ipra_subst graphPrice [valuesAt,Syn.subst_shift,Syn.shift_subst,subst_val,subst_request,
  Fermat.subst_prime]

theorem graph_local (G V : PTm 2) (a : Data 1) (p x W L d T U : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hk : Γ ⊢[PRAAx] le (scalarAt r x) (scalarAt a.columnCount x))
    (price : Γ ⊢[PRAAx] graphPrice s τ h (divisor W L (scalarAt r x)) x)
    (cols : Γ ⊢[PRAAx] TerminalWeightedPrice.pair p (scalar p (-s.rounded.val p x))
      (scalarAt r x) (scalarAt a.modulus x) (scalarAt a.degree x) T U (scalarAt a.rowCount x)
      (scalarAt a.columnCount x) (scalarAt a.entryDegree x))
    (f : let k := scalarAt r x
         let B := S W L k
         Γ ⊢[PRAAx] identity (atInput a x) k T U (padded (transpose B k k) k d) d (padded B k d) d) :
    Γ ⊢[PRAAx] localAt s P τ h r (a.auxiliary r) (ZB.ofNat G) (ZB.ofNat V)
      (a.A r) a.degree p x (unit (scalarAt a.degree x)) := by
  have t := graph_tests s τ h P r (a.auxiliary r) G V (atInput a x) p x W L d T U hp hm price cols f
  exact at_prime s P τ h r (ZB.ofNat G) (ZB.ofNat V) a p x T U _ _ _ _ hp hm hk t

#print axioms graph_local

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
