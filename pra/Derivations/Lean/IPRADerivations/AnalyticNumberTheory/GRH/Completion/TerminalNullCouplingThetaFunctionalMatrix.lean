import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFunctionalData

/-! # Compare the two reduced series at the matrix forms

The source product now uses the Frobenius series over the truncated
polynomial ring. The Fourier product is still taken in its own field
before retaining the first coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis
open Primes (prime)
open MinorSubst (volume)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Algebra
open TerminalJetExponential (scales)
open MinorSubst (degreeWord)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral)
open TerminalModelNumerals (Generated)
open TerminalModelInstances (all_iff)
open WordField (paddedDegree)
open ModularArithmetic (period_of_square)
open HeckeColengthResidueSums (scalarVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M : PRAModel} {x : M.V}

def reducedMatrix (s : CurveBranch) (Ω : Set (Fm PTm 1)) (a : FamilyNetwork 1)
    (H b D I d R S T C X B k P Y : PTm 1) : Prop :=
  let z := curveNetwork s a H d
  let q := pw a.p (d+d)
  let F := paddedDegree a.p H I
  let L := volume z.Q b a.m
  let U := fieldForms a.p I T H z.Q b a.m (TerminalVacuumCyclotomicPrimitiveLabels.labels H) B k
  ∀ i : PTm 1, lt i ((b*a.m)*H) ∈ Ω →
    reducedProducts a.p I F (polynomial a.p F) T d L
      (networkForm q D R S d L P i) (networkForm a.p F (polynomial a.p F) T d L U i)
      (s.reducedSeries a.p I zero zero d (scalarVector a.p I one Y) (unit (monicPacket a.p I zero zero)))
      (s.reducedSeries a.p F (polynomial a.p F) T d C X) ∈ Ω

theorem functional_matrix (s : CurveBranch) (a : FamilyNetwork 1)
    (H b D I d R S U V T C X B k P r h π L Y W A : PTm 1)
    (hp : prime a.p ∈ theory M x) (wide : le (a.p+one) D ∈ theory M x)
    (guard : s.guard a.p ∈ theory M x)
    (packet : parameterPacket (pw a.p (d+d)) a.p D I R S U V ∈ theory M x)
    (data : functionalData s a.p d D I R S π r h L Y W A ∈ theory M x)
    (rows : reducedMatrix s (theory M x) a H b D I d R S T C X B k P L) :
    let w := correctionData a.p d D R S V r h (s.period a.p)
    slopeTests a.p d D R S r h (s.period a.p) ∈ theory M x ∧
    matchedRows s (theory M x) slopeProgram a H b D I d R S T C X B k P w := by
  have base := prepend hp (prepend wide (prepend packet (prepend guard (prepend data
    (by simp [Uses] : Uses (theory M x) [])))))
  have res := functional_data s a.p d D I R S U V π r h L Y W A
    (item base 0) (item base 1) (item base 2) (item base 3) (item base 4)
  have table := close (maximal M x) base res.andE₂
  refine ⟨close (maximal M x) base res.andE₁,fun i hi => ?_⟩
  have ctx := prepend packet (prepend table (prepend (rows i hi) (by simp [Uses] : Uses (theory M x) [])))
  exact close (maximal M x) ctx (entries_of_products slopeProgram _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (item ctx 0) (item ctx 1) (item ctx 2))

#print axioms functional_matrix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
