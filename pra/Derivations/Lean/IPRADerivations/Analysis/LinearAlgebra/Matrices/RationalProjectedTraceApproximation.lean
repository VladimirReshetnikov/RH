import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedCharacters
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectedMass
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.RationalCommonApproximation

/-! # Recover a projected moment from a list of paired trace tests

A common weighted sum of the two families need only approximate one
projected trace on each side. Neither the family nor its weights
need to be stable under multiplication. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra


open GaussianRationalMetric (distanceBounded)
open RationalGaussianEmbedding (embed)
open RationalMatrixAlgebra (matMul)
open RationalMatrixAverages (weighted characters weighted_characters)
open RationalMatrixTraceAndProjectors (matTrace matTrace_well_formed)
open RationalProximity (separationScale eq_of_common_approximation)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U V : PTm 2} {A B P Q m b i N x y : PTm n}

def traceApproximation (c U : PTm 2) (N z x A P m i D : PTm n) :=
  distanceBounded (embed (projectedTrace A P m i))
    (embed (matTrace (matMul (weighted c U N z x m) P m m m) m)) one D

theorem projectedTrace_of_approximations (c : PTm 2) (z : PTm n)
    (h : Γ ⊢[PRAAx] characters U V N P Q m b x y)
    (l : Γ ⊢[PRAAx] traceApproximation c U N z x A P m i
      (separationScale (projectedTrace A P m i) (projectedTrace B Q b i)))
    (r : Γ ⊢[PRAAx] traceApproximation c V N z y B Q b i
      (separationScale (projectedTrace A P m i) (projectedTrace B Q b i))) :
    Γ ⊢[PRAAx] projectedTrace A P m i ≐ projectedTrace B Q b i :=
  eq_of_common_approximation (matTrace_well_formed _ _) (matTrace_well_formed _ _)
    (weighted_characters c z h) l r

#print axioms projectedTrace_of_approximations

end LeanProofs.IPRA.Analysis.RationalCyclicAction
