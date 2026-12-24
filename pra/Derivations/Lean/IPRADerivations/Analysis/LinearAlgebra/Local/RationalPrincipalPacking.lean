import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrincipalSampleBound
import IPRADerivations.Foundations.GeneratedModels.BoundedInjections

/-! # Counting distinct principal ideals in a generated model

The size of the family may be nonstandard. A term computing
a bounded address for each sample suffices if equal addresses
give equal principal ideals. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels (injection_le)
open RationalIntegralBlocks (integerRect)
open RationalOrthogonalBasis (vecZero)

structure PrincipalPacking (M : PRAModel) (x : M.V) (E d y v : PTm 1) (X : PTm 1 → PTm 1) : Prop where
  integral : ∀ i, lt i y ∈ theory M x → integerRect (X i) d one ∈ theory M x
  live : ∀ i, lt i y ∈ theory M x → neg (vecZero (X i) d) ∈ theory M x
  small : ∀ i, lt i y ∈ theory M x → le (norm E d (X i)) v ∈ theory M x
  separate : ∀ i j, lt i y ∈ theory M x → lt j y ∈ theory M x →
    principalMem E d (X i) (X j) ∈ theory M x → (i ≐ j) ∈ theory M x

variable {M : PRAModel} {x : M.V} {E e d D y v : PTm 1}

theorem sample_packing (ord : orderData E e d D ∈ theory M x) (hy : le one y ∈ theory M x) :
    PrincipalPacking M x E d y (densityFactor e d D * y) (principalSample e d D y) where
  integral i _ := ipra_fact [ord] => sample_integer ord y i
  live i _ := ipra_fact [ord,hy] => sample_live ord hy i
  small i _ := ipra_fact [ord] => sample_norm ord y i
  separate _ _ hi hj h := ipra_fact [ord,hy,hi,hj,h] => sample_distinct ord hy hi hj h

theorem PrincipalPacking.count {X : PTm 1 → PTm 1} (p : PrincipalPacking M x E d y v X)
    (f : PTm 2) (N : PTm 1) (into : ∀ i, lt i y ∈ theory M x → lt (inst2 f i (var 0)) N ∈ theory M x)
    (reflects : ∀ i j, lt i y ∈ theory M x → lt j y ∈ theory M x →
      (inst2 f i (var 0) ≐ inst2 f j (var 0)) ∈ theory M x →
      principalMem E d (X i) (X j) ∈ theory M x) :
    le y N ∈ theory M x :=
  injection_le f (var 0) into fun i j hi hj eq => p.separate i j hi hj (reflects i j hi hj eq)

#print axioms sample_packing
#print axioms PrincipalPacking.count

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
