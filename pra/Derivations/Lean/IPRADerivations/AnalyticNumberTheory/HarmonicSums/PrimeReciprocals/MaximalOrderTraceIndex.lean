import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.MaximalOrderBaseIndex
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceLive
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceObservation

/-! # The cyclic index from tests on the original places

For a power basis starting at the unit, the arithmetic trace supplies
the nonzero functional. A single sufficiently large scale is selected
internally, before choosing the actual rows and sample precision. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

open LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicCompactTrace (compactTerm)
open GaussianRationalMetric (bounded)
open RationalArithmetic (multiply)
open RationalBlockTriangular (zeroMat)
open RationalCosetCode (factorMatrix)
open RationalDivision (subtract)
open RationalFunctionalPairing (form)
open RationalGaussianEmbedding (embed)
open RationalMatrixAlgebra (matEq matMul matMul_congr_right matEq_trans matEq_symm)
open RationalRowObservation (read)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (stdCol)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {S P I n : PTm 1}
variable {A C r L J B H T : PTm 1}

/-- Accuracy of the original places for each sufficiently large Q.
The constants J, B and H do not depend on Q. -/
def TraceSamples (M : PRAModel) (x : M.V) (p : OrderProgram) (L K h J B H T : PTm 1) : Prop :=
  ∀ Q, le one Q ∈ theory M x → le T Q ∈ theory M x →
    ∃ (a : PTm 1) (U V : PTm 2), le (realPrecision L Q) a ∈ theory M x ∧
      (∀ j, lt j (halfDegree L) ∈ theory M x → GaussianRowTest M x p.enlarged
        (inst2 U j (var 0)) (inst2 V j (var 0)) Q (J*Q) (Q*B)) ∧
      ∀ j k, lt j (halfDegree L) ∈ theory M x → lt k h ∈ theory M x →
        bounded (embed (subtract (multiply (natCode Q) (fstT (compactTerm a L k j)))
          (multiply (natCode p.denom) (read (inst2 U j (var 0)) K p.d h k)))) H one ∈ theory M x

theorem CyclicInclusion.index_of_observations (c : CyclicInclusion M x p q S P I n)
    (f : Separates M x p.enlarged.E (transportMatrix p p S) p.d n A C r)
    (orig : matEq (matMul S I p.d p.d q.d) I p.d q.d ∈ theory M x)
    (hL : le (succ two) L ∈ theory M x)
    (unit : matEq q.e (stdCol q.d zero) q.d one ∈ theory M x)
    (dim : (p.d ≐ two*(n*halfDegree L)) ∈ theory M x)
    (count : le two (n*halfDegree L) ∈ theory M x)
    (b : le one B ∈ theory M x) (j : le one J ∈ theory M x)
    (samples : TraceSamples M x p L (factorMatrix p.basis I p.d q.d) q.d J B H T) :
    le n (maximalCyclicQuotient p q S P n).card ∈ theory M x := by
  let m := halfDegree L
  let β := traceRow L p.denom q.d
  have hc : le one p.denom ∈ theory M x := by
    ipra_derive []
    exact classDenominator_pos p.d p.D
  have live : neg (matEq (matMul β q.e one q.d one) (zeroMat one one) one one) ∈ theory M x := by
    ipra_derive [hc,hL,unit,ord := c.inclusion.source]
    have pos := le_trans Common.one_le_two (le_trans (le_succ_self two) hL)
    have nz := traceRow_live pos hc ord.andE₂.andE₂.andE₂.andE₂
    ipra_enter [off] with [nz,unit]
    exact nz.impE (matEq_trans (matEq_symm (matMul_congr_right β one q.d one unit)) off)
  let S' := transportMatrix p p S
  let D := p.d * orbitHeightBound S' p.d n
  let J' := two*J*D
  let B' := two*B*D*D
  let W := relativeTrace p q S P n
  let τ := matMul β W one q.d p.d
  let E := one + two*(m*H)
  let F := q.d*(E*succ (RationalEntryHeight.height W q.d p.d))
  let Z := p.d*(F*p.enlarged.D) + (n*m)*B'
  let t := pairingThreshold p.enlarged (form p.enlarged.E p.d τ) J' Z T
  have bb : le one B' ∈ theory M x := by
    unfold B' D
    ipra_derive [b,ord := c.cyclic.generator.source]
    have pos := ord.andE₂.andE₂.andE₂.andE₂
    ipra_pos
  have ready := PeakPlan.choose_precision p.enlarged J' t count bb
  have low : le T t ∈ theory M x := by
    ipra_derive []
    exact le_add_left _ _
  have high := ipra_fact [low,h := ready.2.2] => le_trans low h
  obtain ⟨a,U,V,hp,base,errors⟩ := samples _ ready.1.denom high
  refine c.index_of_base_rows (H := E) f orig dim count b j live T U V base ?_
  exact observation_bound ((PlaceRows.orbit U V S' p.d).matrix_stacked dim)
    dim c.cyclic.positive hL hc ready.1.denom hp errors

#print axioms CyclicInclusion.index_of_observations

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
