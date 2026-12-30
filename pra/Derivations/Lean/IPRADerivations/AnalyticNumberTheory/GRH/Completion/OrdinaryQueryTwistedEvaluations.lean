import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPairedCongruence
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNormalizedEvaluations
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDualIntegral
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalEvaluationCongruence

/-! # Ordinary comparison using a twisted table of evaluations

For a comparison prime the variable data are the weighted tables,
a scalar normalization and the local estimates on the evaluations.
There is no need to construct a second ambient space or its metric.
The short-column congruence is tested separately on the tables
before summing or applying the inverse of the shared metric. -/

set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 62500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra

open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianRationalRowIndependence (transpose)
open OrdinaryInvolutionQueryRule (Request)
open Primes (prime)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral)
open RationalDivision (divide)
open RationalLiftCompression (pairing)
open RationalMatrixAlgebra (identityMat integralRect matEq matMul)
open RationalMatrixScaling (scaleMat)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMatrixValuation (modAt)
open RationalPositiveDefiniteInverse (ratInv)
open RationalPrimeValuation (nonzero value ratio)
open RationalProjectedEnergy (integral_dual_metric)
open RationalRealification (realify scalarAction scalarNormSq repeatRows)
open RationalRowProducts (assembly separated splitTables combine evaluations twisted_evaluations
  modularFactors evaluation_test)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric)

variable {D : PRAModel} {t : D.V}

theorem pairedPrime_of_twisted_evaluations (q : Request) (r v e M X R p : PTm 1)
    {h w E Q F S h' w' Q' F' T cost : PTm 2}
    {A B s x G V m f d z L a b P a' b' x' α g J j l u W : PTm 1}
    (hp : prime p ∈ theory D t)
    (gs : symmetric G m ∈ theory D t)
    (hs : symmetric (realify A B s s) (s*two) ∈ theory D t)
    (hn : nonzero (determinant (realify A B s s) (s*two)) ∈ theory D t)
    (nz : nonzero (scalarNormSq a b) ∈ theory D t)
    (nz' : nonzero (scalarNormSq a' b') ∈ theory D t)
    (base : separated h w E Q F S s m x G V (e*v) f d z L a b P ∈ theory D t)
    (split : splitTables h' Q' (repeatRows S) F' (s*two) f d x' z ∈ theory D t)
    (first : matEq (matMul (scalarAction a' b' s) (combine h' w' Q' (s*two) f x')
      (s*two) (s*two) f) P (s*two) f ∈ theory D t) :
    let k := e*v
    let n := s*two
    let H := realify A B s s
    let c := multiply α (multiply g g)
    let U := assembly c G H h w E n m x
    let ρ := divide (scalarNormSq a b) (scalarNormSq a' b')
    let Z := evaluations h' w' F' n d k x' L
    le k n ∈ theory D t →
    matEq (matMul (transpose J n n) H n n n) (scaleMat g (identityMat n) n n) n n ∈ theory D t →
    integralRect p (scaleMat g J n n) n n ∈ theory D t → integral p α ∈ theory D t →
    integralRect p (scaleMat (ratio p j zero) Z n k) n k ∈ theory D t →
    integralRect p (matMul (combine h' w' T n u x') W n u (e*r)) n (e*r) ∈ theory D t →
    modularFactors p l h' w' cost F' T n d x' (matMul L X d k (e*r)) (e*r) u W ∈ theory D t →
    zle (requiredOrder q r v e M p + ZT.ofNat (two * (PTm.monus k (e*r) * j + u*l)))
      (ZT.ofNat (two*(e*r)*l) + ZT.ofNat k * value p (divide R ρ)) ∈ theory D t →
    pairedPrime q r v e M G V U m X R p (theory D t) := by
  intro k n H c U ρ Z dim dual ij ia den model rows bound
  let K := scaleMat c (ratInv H n) n n
  have cmp : (nonzero ρ ⋏ matEq (metricGram K Z n k)
      (scaleMat ρ (pairing G V U m k) k k) k k) ∈ theory D t := by
    ipra_derive [gs,hs,hn,nz,nz',base,split,first]
    exact twisted_evaluations c gs hs hn nz nz' base split first
  obtain ⟨hr,eq⟩ := mem_and_iff.mp cmp
  have form : integralRect p K n n ∈ theory D t := by
    ipra_derive [hp,hn,dual,ij,ia]
    exact integral_dual_metric hp hn dual ij ia
  have test : (integralRect p (matMul Z X n k (e*r)) n (e*r) ⋏ modAt p l
      (matMul Z X n k (e*r)) (matMul (combine h' w' T n u x') W n u (e*r)) n (e*r))
      ∈ theory D t := by
    ipra_derive [hp,model,rows]
    exact evaluation_test hp model rows
  obtain ⟨short,cong⟩ := mem_and_iff.mp test
  exact pairedPrime_of_mod_factor q r v e M G V U m X R p hp hr eq dim form den short cong bound

#print axioms pairedPrime_of_twisted_evaluations

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
