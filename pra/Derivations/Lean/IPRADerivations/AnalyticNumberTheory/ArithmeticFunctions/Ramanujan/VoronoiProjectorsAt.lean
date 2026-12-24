import IPRADerivations.Analysis.LinearAlgebra.Local.RationalProjectorLabels
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiPrefixProjection

/-! # Place and prefix projectors at a split prime

A single system of rows and its inverse work for every translate,
place and prefix. Keep the witnesses fixed throughout the product. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open Primes (prime)
open ModularArithmetic.Jacobi (splitRows placeSelector selector_pair selector_projects)
open LeanProofs.IPRA.Analysis
open RationalBoundedInputs (ReductionAt ProjectorAt)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (identityMat integralRect matMul)
open RationalMatrixValuation (modAt)
open RationalResidueProjector (complement orthogonal)
open RationalStarAlgebraTraceForm (inRegAlg)

structure SplitProjectors (D : PRAModel) (x : D.V) (q h M E e T m H R : PTm 1) : Prop where
  prime : prime q ∈ theory D x
  pos : le one h ∈ theory D x
  level : (pred q ≐ h*M) ∈ theory D x
  regular : inRegAlg E e m T ∈ theory D x
  integral : integerRect T m m ∈ theory D x
  rows : splitRows q h M T m H ∈ theory D x
  left : integralRect q R m M ∈ theory D x
  inverse : modAt q one (matMul R H m M m) (identityMat m) m m ∈ theory D x

namespace SplitProjectors

variable {D : PRAModel} {x : D.V} {q h M E e T m H R C d i : PTm 1}

theorem place (s : SplitProjectors D x q h M E e T m H R)
    (b : ReductionAt D x E e m C d) (hi : lt i M ∈ theory D x) :
    ProjectorAt D x q E e m (placeSelector q h T m i) := by
  let A := placeSelector q h T m i
  have both : (integerRect A m m ⋏ inRegAlg E e m A) ∈ theory D x := by
    ipra_derive [field := b.field,reg := s.regular,ht := s.integral]
    have pair := (selector_pair q h i field.andE₁.andE₁ reg ht).andE₂.andE₂
    exact .andI pair.andE₁ pair.andE₂.andE₁
  refine ⟨both.2,both.1,?_⟩
  ipra_derive [hq := s.prime,hh := s.pos,level := s.level,hi,ht := s.integral,
    rows := s.rows,ir := s.left,inv := s.inverse]
  exact selector_projects hq hh level hi ht rows ir inv

theorem prefix_projector (s : SplitProjectors D x q h M E e T m H R)
    (b : ReductionAt D x E e m C d) (j v : PTm 1) (hi : le i M ∈ theory D x) :
    ProjectorAt D x q E e m (selectors q h M j v T m i) := by
  let A := selectors q h M j v T m i
  have both : (integerRect A m m ⋏ inRegAlg E e m A) ∈ theory D x := by
    ipra_derive [field := b.field,reg := s.regular,ht := s.integral]
    exact selectors_closed q h M j v i field.andE₁.andE₁ reg ht
  refine ⟨both.2,both.1,?_⟩
  ipra_derive [hq := s.prime,hh := s.pos,level := s.level,hi,field := b.field,reg := s.regular,
    ht := s.integral,rows := s.rows,ir := s.left,inv := s.inverse]
  exact selectors_project j v hq hh level hi field.andE₁.andE₁ reg ht rows ir inv

theorem separate (s : SplitProjectors D x q h M E e T m H R)
    (b : ReductionAt D x E e m C d) (j v : PTm 1) (hi : lt i M ∈ theory D x) :
    orthogonal q (complement (selectors q h M j v T m i) m)
      (complement (placeSelector q h T m i) m) m ∈ theory D x := by
  ipra_derive [hq := s.prime,hh := s.pos,level := s.level,hi,field := b.field,reg := s.regular,
    ht := s.integral,rows := s.rows,ir := s.left,inv := s.inverse]
  exact selectors_separate j v hq hh level hi field.andE₁.andE₁ reg ht rows ir inv

#print axioms place
#print axioms prefix_projector
#print axioms separate

end SplitProjectors
end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
