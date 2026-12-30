import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryProjectedProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGramRowFloor

/-! # Transporting local Gram estimates between marked tests

The projected matrix is one factor of the Gram form. The metric
and the common completed basis supply the other factors. Compare
the projected determinants by marked correspondences, then compute
signed row and column costs in the local form. -/

set_option autoImplicit false
set_option maxHeartbeats 5300000
set_option maxRecDepth 52700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open OrdinaryInvolutionQueryRule (Request)
open Primes (prime)
open RationalArgmin (rationalEq)
open RationalDeterminantGramMatrix (gramMatrix)
open RationalDiagonalMatrix (rowColumnCost)
open RationalDivision (rationalEq_of_eq rationalEq_refl rationalEq_trans)
open RationalGramVolume (changedCost changed_bound scan_bound)
open RationalMatrixAlgebra (determinant_congr)
open RationalMatrixProductDeterminant (product)
open RationalPrimeValuation (nonzero value)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {D : PRAModel} {t : D.V} (a b : MarkedTest) (q : Request)

def MarkedTest.matrix : PTm 1 :=
  (markedProjection q a.witness).projectedTest a.H a.i a.x

theorem MarkedTest.same_at (m : PTm 1) (guard : q.supplyGuard q.tailOrder ∈ theory D t)
    (dim : ((markedProjection q a.witness).columns ≐ m) ∈ theory D t)
    (cmp : b.comparison a q (theory D t)) :
    rationalEq (determinant (b.matrix q) m) (determinant (a.matrix q) m) ∈ theory D t := by
  rcases cmp with rfl | rows
  · exact of_derivation .nil (rationalEq_refl _)
  obtain ⟨size,eq⟩ := mem_and_iff.mp (query_determinants_of_correspondences q b.witness a.witness
    b.H a.H b.i a.i b.x a.x guard rows)
  ipra_derive [size,eq,dim]
  exact rationalEq_trans (rationalEq_of_eq (determinant_congr (.eqRefl _) (size.eqTrans dim).eqSymm))
    (rationalEq_trans eq (rationalEq_of_eq (determinant_congr (.eqRefl _) dim)))

variable (r v e M H Y y : PTm 1)

def MarkedTest.scanAt (Ω : Set (Fm PTm 1)) (p : PTm 1) : Prop :=
  let m := e*v
  ∃ (c : MarkedTest) (K : PTm 1),
    let G := gramMatrix (product K (c.matrix q) m) Y m
    let left := requiredOrder q r v e M p + value p (determinant K m)
    let right := value p (determinant H m) + value p y
    c.comparison a q Ω ∧ nonzero (determinant K m) ∈ Ω ∧
      (zle (left + rowColumnCost p G m) right ∈ Ω ∨
        ∃ U V, nonzero (determinant U m) ∈ Ω ∧ nonzero (determinant V m) ∈ Ω ∧
          zle (left + changedCost p U G V m) right ∈ Ω)

theorem MarkedTest.split_of_scan (p : PTm 1)
    (guard : q.supplyGuard q.tailOrder ∈ theory D t)
    (dim : ((markedProjection q a.witness).columns ≐ e*v) ∈ theory D t)
    (ha : nonzero (determinant (product H (a.matrix q) (e*v)) (e*v)) ∈ theory D t)
    (hy : nonzero (determinant Y (e*v)) ∈ theory D t)
    (hp : prime p ∈ theory D t)
    (test : a.scanAt q r v e M H Y y (theory D t) p) :
    let m := e*v
    let g := determinant (gramMatrix (product H (a.matrix q) m) Y m) m
    localSplit q r v e M p g y ∈ theory D t := by
  intro m g
  obtain ⟨c,K,cmp,hk,scan⟩ := test
  have same := a.same_at c q m guard dim cmp
  rcases scan with cost | ⟨U,V,hu,hv,cost⟩
  · ipra_derive [hp,ha,hk,hy,same,cost]
    exact scan_bound hp ha hk hy same cost
  · ipra_derive [hp,ha,hk,hy,same,hu,hv,cost]
    exact changed_bound hp ha hk hy same hu hv cost

#print axioms MarkedTest.same_at
#print axioms MarkedTest.split_of_scan

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
