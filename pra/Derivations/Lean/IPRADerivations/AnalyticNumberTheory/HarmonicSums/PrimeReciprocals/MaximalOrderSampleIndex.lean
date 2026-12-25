import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrderSampleTest
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.MaximalOrderOriginalIndex

/-! # A cyclic index criterion entirely on the original samples

Choose the precision and the two rational rows together. The basis
change, rounding, Gaussian tests and observation estimates are all
derived after this choice. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

open LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicCompactTrace (compactTerm)
open RationalArgmin (rationalEq)
open RationalFunctionalPairing (SampleBounds)
open RationalMatrixAlgebra (matEq matMul)
open RationalRowObservation (read)
open RationalStarAlgebraTraceForm (stdCol)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {S P I n : PTm 1}
variable {A C r L J H h T : PTm 1}

/-- At all sufficiently large scales, sample the original power basis
with fixed coordinate bound J and multiplication error at most H/Q. -/
def PowerSamples (M : PRAModel) (x : M.V) (p : OrderProgram) (L I h J H T : PTm 1) : Prop :=
  ∀ Q, le one Q ∈ theory M x → le T Q ∈ theory M x →
    ∃ (a : PTm 1) (R W : PTm 2), le (realPrecision L Q) a ∈ theory M x ∧
      (∀ j, lt j (halfDegree L) ∈ theory M x → SampleBounds M x p.E p.d
        (inst2 R j (var 0)) (inst2 W j (var 0)) Q J H) ∧
      ∀ j k, lt j (halfDegree L) ∈ theory M x → lt k h ∈ theory M x →
        rationalEq (read (inst2 R j (var 0)) I p.d h k) (fstT (compactTerm a L k j)) ∈ theory M x

theorem PowerSamples.original (s : PowerSamples M x p L I h J H T)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x) :
    OriginalSamples M x p L I h (p.sampleSize J) (p.sampleCost J H) T := by
  intro Q hQ hT
  obtain ⟨a,R,W,prec,tests,agree⟩ := s Q hQ hT
  exact ⟨a,R,W,prec,fun j hj => OrderProgram.sample_test (p := p) ord hQ (tests j hj),agree⟩

theorem CyclicInclusion.index_of_samples (c : CyclicInclusion M x p q S P I n)
    (f : Separates M x p.enlarged.E (transportMatrix p p S) p.d n A C r)
    (orig : matEq (matMul S I p.d p.d q.d) I p.d q.d ∈ theory M x)
    (hL : le (succ two) L ∈ theory M x)
    (unit : matEq q.e (stdCol q.d zero) q.d one ∈ theory M x)
    (dim : (p.d ≐ two*(n*halfDegree L)) ∈ theory M x)
    (count : le two (n*halfDegree L) ∈ theory M x)
    (samples : PowerSamples M x p L I q.d J H T) :
    le n (maximalCyclicQuotient p q S P n).card ∈ theory M x := by
  refine c.index_of_original f orig hL unit dim count ?_ ?_
    (samples.original c.cyclic.generator.source)
  all_goals
    ipra_derive []
    exact Common.one_le_succ _

#print axioms PowerSamples.original
#print axioms CyclicInclusion.index_of_samples

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
