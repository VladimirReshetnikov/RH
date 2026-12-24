import IPRADerivations.Analysis.LinearAlgebra.Local.RationalProjectorEndpoint
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiProjectorsAt
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiReaderTerms

/-! # Reading a single step of a Jacobi product

A selected place multiplies the prefix on the left. Commutativity of
regular multiplication puts it in the second slot of the label law.
On a skipped step the same law applies with the identity projector. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi.SplitProjectors

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open ModularArithmetic.Jacobi (placeSelector)
open LeanProofs.IPRA.Analysis
open RationalBoundedInputs (ReductionAt PairLabels store readerOp)
open RationalBlockRank (regular_comm)
open RationalMatrixAlgebra (matEq matEq_trans matEq_of_eq matMul matMul_id_right)
open RationalResidueProjector (orthogonal_complement_identity)

variable {D : PRAModel} {x : D.V} {q h M E e T m H R C d i j v y : PTm 1}
variable {f : PTm 2} {g : PTm 3} {L : PTm 1 → PTm 1 → PTm 1 → Prop}

theorem read_take (s : SplitProjectors D x q h M E e T m H R) (b : ReductionAt D x E e m C d)
    (labels : PairLabels D x E e m C f g y L) (large : lt C q ∈ theory D x)
    (hi : lt i M ∈ theory D x) (on : (primeMask q h M j v i ≐ one) ∈ theory D x) :
    let w := pairT (inst2 f (store m C one e) y) y
    let z := prefixData q h M j v T m E C y
    (inst2 (prefixReader f) (succ i) z ≐ inst3 (readerOp g) (inst2 (prefixReader f) i z)
      (inst2 (placeReader f) i (placeData q h T m E C y)) w) ∈ theory D x := by
  intro w z
  have a := s.prefix_projector b j v (i := i) (by ipra_derive [hi]; exact le_of_lt hi)
  have p := s.place b hi
  have u := s.prefix_projector b j v (i := succ i) hi
  have eq : matEq (matMul (selectors q h M j v T m i) (placeSelector q h T m i) m m m)
      (selectors q h M j v T m (succ i)) m m ∈ theory D x := by
    ipra_derive [field := b.field,ra := a.reg,rp := p.reg,on]
    exact matEq_trans (regular_comm field.andE₁ ra rp) (matEq_of_eq (selectors_take T m on).eqSymm)
  have step := labels.reader_product b s.prime large a p u (s.separate b j v hi) eq
  ipra_derive [step]
  exact (prefixReader_at f q h M j v T m E C y (succ i)).eqTrans (step.eqTrans
    (congrInst3 (readerOp g) (prefixReader_at f q h M j v T m E C y i).eqSymm
      (placeReader_at f q h T m E C y i).eqSymm (.eqRefl w)))

theorem read_skip (s : SplitProjectors D x q h M E e T m H R) (b : ReductionAt D x E e m C d)
    (labels : PairLabels D x E e m C f g y L) (large : lt C q ∈ theory D x)
    (hi : lt i M ∈ theory D x) (off : (primeMask q h M j v i ≐ zero) ∈ theory D x) :
    let o := inst2 f (store m C one e) y
    let z := prefixData q h M j v T m E C y
    (inst2 (prefixReader f) (succ i) z ≐
      inst3 (readerOp g) (inst2 (prefixReader f) i z) o (pairT o y)) ∈ theory D x := by
  intro o z
  have a := s.prefix_projector b j v (i := i) (by ipra_derive [hi]; exact le_of_lt hi)
  have u := s.prefix_projector b j v (i := succ i) hi
  have step := labels.reader_product b s.prime large a (b.identity_projector s.prime) u
    (by ipra_derive [hq := s.prime]; exact orthogonal_complement_identity _ _ hq)
    (by
      ipra_derive [off]
      exact matEq_trans (matMul_id_right _ _ _) (matEq_of_eq (selectors_skip T m off).eqSymm))
  ipra_derive [step,unit := labels.reader_identity b s.prime large]
  exact (prefixReader_at f q h M j v T m E C y (succ i)).eqTrans (step.eqTrans
    (congrInst3 (readerOp g) (prefixReader_at f q h M j v T m E C y i).eqSymm unit
      (.eqRefl (pairT o y))))

#print axioms read_take
#print axioms read_skip

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi.SplitProjectors
