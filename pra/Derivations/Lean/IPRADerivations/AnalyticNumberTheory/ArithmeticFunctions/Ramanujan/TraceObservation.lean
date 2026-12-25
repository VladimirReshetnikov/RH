import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceRowBound
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitObservation

/-! # Recovering the trace row from individual primitive power samples -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2100000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (bounded)
open RationalArithmetic (multiply)
open RationalDivision (subtract)
open RationalGaussianEmbedding (embed)
open RationalRowObservation (read)
open RationalSignedInteger (natCode)
open RationalSignedTranspose (evenPrefix)
open GRH.TerminalVacuumCyclotomicCompactTrace (compactBody compactTerm compact_at)
open GRH.TerminalVacuumRamanujanMobius (data)
open GaussianRationalReciprocal (bound_congr)
open RationalAlgebra (multiply_congr)
open RationalDivision (subtract_congr)
open RationalEmbeddedLength (entries)
open RationalGaussianEmbedding (embed_congr)
open RationalGaussianRealPart (realBody)
open RationalIntegralRepresentation (PlaceRows)
open RationalMatrixAlgebra (matMul)
open RationalMatrixScaling (scaleMat)
open RationalMatrixTraceAndProjectors (matSub)

variable {M : PRAModel} {x : M.V} {U V : PTm 2} {S d G n K h p P Q c H : PTm 1}

theorem observation_bound
    (s : (PlaceRows.orbit U V S d).stacked M x n (halfDegree P) G d)
    (dim : (d ≐ two*(n*halfDegree P)) ∈ theory M x) (hn : le one n ∈ theory M x)
    (hP : le (succ two) P ∈ theory M x) (hc : le one c ∈ theory M x)
    (hQ : le one Q ∈ theory M x) (hp : le (realPrecision P Q) p ∈ theory M x)
    (errors : ∀ j k, lt j (halfDegree P) ∈ theory M x → lt k h ∈ theory M x →
      bounded (embed (subtract (multiply (natCode Q) (fstT (compactTerm p P k j)))
        (multiply (natCode c) (read (inst2 U j (var 0)) K d h k)))) H one ∈ theory M x) :
    entries (matSub (scaleMat (natCode Q) (traceRow P c h) one h)
      (matMul (evenPrefix G d (halfDegree P)) K one d h) one h)
      one h (one + two*(halfDegree P * H)) ∈ theory M x := by
  apply traceRow_bound hP hc hQ hp
  intro k hk
  refine s.observation_bound dim hn hk (realBody compactBody) (data p P k) ?_
  intro j hj
  ipra_derive [err := errors j k hj hk]
  have point : inst2 (realBody compactBody) j (data p P k) =
      fstT (inst2 compactBody j (data p P k)) := by simp only [realBody,inst2,subst_fstT]
  rw [point]
  exact bound_congr (embed_congr (subtract_congr
    (multiply_congr (.eqRefl _) (congrFst (compact_at p P k j)).eqSymm) (.eqRefl _)))
    (.eqRefl _) (.eqRefl _) err

#print axioms observation_bound

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan
