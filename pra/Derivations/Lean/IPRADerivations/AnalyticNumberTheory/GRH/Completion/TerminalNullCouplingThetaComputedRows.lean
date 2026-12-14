import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaMatchedRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSlopeTransport
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSlopeReconstruction

/-! # Eliminate the choice of a correction from the matrix comparison

The same program provides every row. Its parameters depend only on
the high precision packet and the velocity data. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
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

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M : PRAModel} {x : M.V}

def correctionData (p d D R S V a h m : PTm n) :=
  slopeCode (pw p (d+d)) p D R S V m (slopeData p (d+d) D R S d a h)
ipra_subst correctionData [subst_slopeCode,subst_slopeData,pw]

theorem computed_slope (p d D I R S U V a h m : PTm 1)
    (hp : prime p ∈ theory M x) (wide : le (p+one) D ∈ theory M x)
    (packet : parameterPacket (pw p (d+d)) p D I R S U V ∈ theory M x)
    (div : slopeTests p d D R S a h m ∈ theory M x) :
    let q := pw p (d+d)
    let w := correctionData p d D R S V a h m
    correctionOrder slopeProgram q D w ∈ theory M x ∧
    slopeRows slopeProgram p (d+d) D R S (MonicBasis.basis q D one) d a h m w ∈ theory M x := by
  have base := prepend hp (prepend wide (prepend packet (prepend div (by simp [Uses] : Uses (theory M x) []))))
  exact ⟨close (maximal M x) base (slope_program_order _ _ _ _ _ _ _ _),
    close (maximal M x) base (slope_rows_of_tests p d D I R S U V a h m
      (item base 0) (item base 1) (item base 2) (item base 3))⟩

theorem computed_rows (s : CurveBranch) (f : PTm 2) (a : FamilyNetwork 1)
    (H b D I d R S U V T Z A B k P r h u : PTm 1)
    (hp : prime a.p ∈ theory M x) (wide : le (a.p+one) D ∈ theory M x)
    (packet : parameterPacket (pw a.p (d+d)) a.p D I R S U V ∈ theory M x)
    (low : correctionOrder f (pw a.p (d+d)) D u ∈ theory M x)
    (rows : slopeRows f a.p (d+d) D R S (MonicBasis.basis (pw a.p (d+d)) D one)
      d r h (s.period a.p) u ∈ theory M x)
    (matched : matchedRows s (theory M x) f a H b D I d R S T Z A B k P u) :
    let w := correctionData a.p d D R S V r h (s.period a.p)
    slopeTests a.p d D R S r h (s.period a.p) ∈ theory M x ∧
    matchedRows s (theory M x) slopeProgram a H b D I d R S T Z A B k P w := by
  have base := prepend hp (prepend wide (prepend packet (prepend rows (by simp [Uses] : Uses (theory M x) []))))
  have div := close (maximal M x) base (slope_tests_of_rows f _ _ _ _ _ _ _ _ _ _ _ _
    (item base 0) (item base 1) (item base 2) (item base 3))
  obtain ⟨lo,eq⟩ := computed_slope _ _ _ _ _ _ _ _ _ _ _ hp wide packet div
  refine ⟨div,fun i hi => ?_⟩
  have e := matched i hi
  have ctx := prepend hp (prepend wide (prepend packet (prepend low (prepend lo (prepend rows
    (prepend eq (prepend e (by simp [Uses] : Uses (theory M x) []))))))))
  exact close (maximal M x) ctx (transport_projected_entries f slopeProgram a.p d D I R S U V r h
    (s.period a.p) u (correctionData a.p d D R S V r h (s.period a.p)) _ _ _ _ _ _ _
    (item ctx 0) (item ctx 1) (item ctx 2) (item ctx 3) (item ctx 4)
    (item ctx 5) (item ctx 6) (item ctx 7))

#print axioms computed_slope
#print axioms computed_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
