import IPRADerivations.Analysis.LinearAlgebra.Local.RationalProjectorEndpoint
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiJacobiFactorization
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiProjectorsAt

/-! # The label of the full Jacobi product

The Jacobi matrix and its companion give the principal factorization
at the last prefix. Its reader therefore returns the stored unit. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi.SplitProjectors

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open ModularArithmetic.Jacobi (jacobiMatrix companionMatrix matrix_integers)
open ModularArithmetic.TeichmullerWeights (sum_regular)
open LeanProofs.IPRA.Analysis
open RationalBoundedInputs (ReductionAt PairLabels reader store)
open RationalCyclicAction (power)
open RationalIntegralBlocks (integerRect)
open RationalLevelPrefix (nextRow)
open RationalLocalInversion (scaleMat)
open RationalLocalModuleLength (peDivRect)
open RationalMatrixAlgebra (matEq matMul identityMat)
open RationalResidueProjector (orthogonal complement)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (inRegAlg)

variable {D : PRAModel} {x : D.V} {q h M E e T m H R C d y j v : PTm 1}
variable {f : PTm 2} {g : PTm 3} {L : PTm 1 → PTm 1 → PTm 1 → Prop}

theorem endpoint (s : SplitProjectors D x q h M E e T m H R)
    (b : ReductionAt D x E e m C d) (labels : PairLabels D x E e m C f g y L)
    (large : lt C q ∈ theory D x) (hm : le two M ∈ theory D x)
    (period : matEq (power T m M) (identityMat m) m m ∈ theory D x)
    (live : neg (peDivRect q one (nextRow H one m) one m) ∈ theory D x)
    (unit : (gcd v M ≐ one) ∈ theory D x) (hj : neg (dvd M j) ∈ theory D x)
    (next : neg (dvd M (succ j)) ∈ theory D x) :
    (reader f q E m C (selectors q h M j v T m M) y ≐ inst2 f (store m C one e) y) ∈
      theory D x := by
  let U := selectors q h M j v T m M
  let J := jacobiMatrix q j v T m
  let K := companionMatrix q j v T m
  have full : le M M ∈ theory D x := by ipra_derive []; exact le_refl M
  have reg : (inRegAlg E e m J ⋏ inRegAlg E e m K) ∈ theory D x := by
    ipra_derive [field := b.field,rt := s.regular]
    have alg := field.andE₁.andE₁
    exact .andI (sum_regular _ _ _ _ _ alg rt) (sum_regular _ _ _ _ _ alg rt)
  have ints : (integerRect J m m ⋏ integerRect K m m) ∈ theory D x := by
    ipra_derive [ht := s.integral]
    exact matrix_integers q j v ht
  have fac : (matEq (matMul J K m m m) (scaleMat (natCode q) (identityMat m) m m) m m ⋏
      orthogonal q J (complement U m) m ⋏ orthogonal q K U m) ∈ theory D x := by
    ipra_derive [hq := s.prime,hh := s.pos,level := s.level,hm,unit,hj,next,field := b.field,
      rt := s.regular,ht := s.integral,period,rows := s.rows,live,ir := s.left,inv := s.inverse]
    exact jacobi_factorization hq hh level hm unit hj next field rt ht period rows live ir inv
  exact labels.reader_terminal (J := J) (K := K) b s.prime large (s.prefix_projector b j v full)
    reg.1 reg.2 ints.1 ints.2 fac.1 fac.2.2 fac.2.1

#print axioms endpoint

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi.SplitProjectors
