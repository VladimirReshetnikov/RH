import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrderRestriction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRoundedPlace
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRoundedRows
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.MaximalOrderTraceIndex

/-! # The cyclic index from samples on the original upper basis

Round after the change of basis and read through its inverse.
Agreement with the lower powers before rounding gives a uniform
observation bound at every admissible scale. -/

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
open RationalCosetCode (factorMatrix)
open RationalIntegerRounding (roundedRows roundedRows_at)
open RationalMatrixAlgebra (matEq matMul)
open RationalRowObservation (read)
open RationalStarAlgebraTraceForm (stdCol)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {S P I n : PTm 1}
variable {A C r L J B h T : PTm 1}

/-- The unrounded real row restricts to the prescribed primitive
powers. Size and multiplication are tested after rounding both rows. -/
def OriginalSamples (M : PRAModel) (x : M.V) (p : OrderProgram) (L I h J B T : PTm 1) : Prop :=
  ∀ Q, le one Q ∈ theory M x → le T Q ∈ theory M x →
    ∃ (a : PTm 1) (R W : PTm 2), le (realPrecision L Q) a ∈ theory M x ∧
      (∀ j, lt j (halfDegree L) ∈ theory M x → RoundedPlaceTest M x p
        (inst2 R j (var 0)) (inst2 W j (var 0)) Q (J*Q) (Q*B)) ∧
      ∀ j k, lt j (halfDegree L) ∈ theory M x → lt k h ∈ theory M x →
        rationalEq (read (inst2 R j (var 0)) I p.d h k) (fstT (compactTerm a L k j)) ∈ theory M x

theorem OriginalSamples.observations (s : OriginalSamples M x p L I h J B T)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x) :
    TraceSamples M x p L (factorMatrix p.basis I p.d h) h J B (p.restrictionBudget I h) T := by
  intro Q hQ hT
  obtain ⟨a,R,W,prec,test,agree⟩ := s Q hQ hT
  refine ⟨a,roundedRows R p.basis p.d Q p.denom,roundedRows W p.basis p.d Q p.denom,prec,?_,?_⟩
  · intro j hj
    rw [roundedRows_at,roundedRows_at]
    exact (test j hj).test
  · intro j k hj hk
    rw [roundedRows_at]
    ipra_derive [ord,hk,value := agree j k hj hk]
    exact OrderProgram.read_bound (p := p) Q ord hk value

theorem CyclicInclusion.index_of_original (c : CyclicInclusion M x p q S P I n)
    (f : Separates M x p.enlarged.E (transportMatrix p p S) p.d n A C r)
    (orig : matEq (matMul S I p.d p.d q.d) I p.d q.d ∈ theory M x)
    (hL : le (succ two) L ∈ theory M x)
    (unit : matEq q.e (stdCol q.d zero) q.d one ∈ theory M x)
    (dim : (p.d ≐ two*(n*halfDegree L)) ∈ theory M x)
    (count : le two (n*halfDegree L) ∈ theory M x)
    (b : le one B ∈ theory M x) (j : le one J ∈ theory M x)
    (samples : OriginalSamples M x p L I q.d J B T) :
    le n (maximalCyclicQuotient p q S P n).card ∈ theory M x :=
  c.index_of_observations f orig hL unit dim count b j
    (samples.observations c.cyclic.generator.source)

#print axioms OriginalSamples.observations
#print axioms CyclicInclusion.index_of_original

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
