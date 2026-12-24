import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiPrefixLabels
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiReaderEndpoint
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiReaderStep

/-! # Principal products for the split-place reader

All Jacobi products are read by one program. The value map used
for calibration enters this calculation only through its value
at zero. No additive law on arbitrary label codes is assumed. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi.SplitProjectors

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Analysis
open RationalBoundedInputs (ReductionAt PairLabels store readerOp subst_reader)
open RationalCyclicAction (power)
open RationalLevelPrefix (nextRow)
open RationalLocalModuleLength (peDivRect)
open RationalMatrixAlgebra (matEq identityMat)

variable {D : PRAModel} {x : D.V} {q h M E e T m H R C d j v y : PTm 1}
variable {V f : PTm 2} {g : PTm 3} {L : PTm 1 → PTm 1 → PTm 1 → Prop}

theorem prefixes (s : SplitProjectors D x q h M E e T m H R) (b : ReductionAt D x E e m C d)
    (labels : PairLabels D x E e m C f g y L) (large : lt C q ∈ theory D x)
    (hm : le two M ∈ theory D x) (period : matEq (power T m M) (identityMat m) m m ∈ theory D x)
    (live : neg (peDivRect q one (nextRow H one m) one m) ∈ theory D x)
    (origin : (inst2 V zero (pairT (inst2 f (store m C one e) y) y) ≐
      inst2 f (store m C one e) y) ∈ theory D x)
    (unit : (gcd v M ≐ one) ∈ theory D x) (hj : neg (dvd M j) ∈ theory D x)
    (next : neg (dvd M (succ j)) ∈ theory D x) :
    PrefixLabels D x V (readerOp g) (placeReader f) q h M j v (placeData q h T m E C y)
      (pairT (inst2 f (store m C one e) y) y) (prefixReader f) (prefixData q h M j v T m E C y) where
  initial := by
    ipra_derive [start := labels.reader_identity b s.prime large,origin]
    refine (prefixReader_at f q h M j v T m E C y zero).eqTrans ?_
    ipra_rw [selectors_zero] using [subst_reader]
    exact start.eqTrans origin.eqSymm
  terminal := by
    ipra_derive [last := s.endpoint b labels large hm period live unit hj next,origin]
    exact (prefixReader_at f q h M j v T m E C y M).eqTrans (last.eqTrans origin.eqSymm)
  omitted i hi off := by
    ipra_derive [step := s.read_skip b labels large hi off,origin]
    exact step.eqTrans (congrInst3 _ (.eqRefl _) origin.eqSymm (.eqRefl _))
  selected _ hi on := s.read_take b labels large hi on

theorem reader_products (c : PTm 1) (s : SplitProjectors D x q h M E e T m H R)
    (b : ReductionAt D x E e m C d) (labels : PairLabels D x E e m C f g y L)
    (large : lt C q ∈ theory D x) (hm : le two M ∈ theory D x)
    (period : matEq (power T m M) (identityMat m) m m ∈ theory D x)
    (live : neg (peDivRect q one (nextRow H one m) one m) ∈ theory D x)
    (origin : (inst2 V zero (pairT (inst2 f (store m C one e) y) y) ≐
      inst2 f (store m C one e) y) ∈ theory D x) :
    principalProducts V (readerOp g) (placeReader f) q h M c (placeData q h T m E C y)
      (pairT (inst2 f (store m C one e) y) y) ∈ theory D x := by
  refine products_of_rows _ _ _ fun j _ hj next => principal_row_of_prefix _ _ _ ?_
  intro v _ unit
  exact ⟨_,_,s.prefixes b labels large hm period live origin unit hj next⟩

#print axioms prefixes
#print axioms reader_products

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi.SplitProjectors
