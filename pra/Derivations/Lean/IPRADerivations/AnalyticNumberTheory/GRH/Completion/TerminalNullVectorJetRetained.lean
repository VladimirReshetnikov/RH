import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorJetSource

/-! Projecting the weighted vector of retained minors gives the actual
input to the comparison, at the precision used by the jet estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 1740000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorJet

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open Fermat (subst_prime)
open GaussianRationalSyntheticBounds (natCode natCode_congr subst_natCode natCode_multiply)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative multiply_associative)
open RationalIntegerNormalization (normalize integerCode)
open RationalDeterminantPrimeIntegral (integral)
open RationalSupMetric (numeratorOf denominatorOf)
open TerminalJetDivisibility (coefficient subst_coefficient)
open HeckeColengthResidueSums (coordinateBody coordinate_body_at weightedCoordinate weightedVector
  weighted_vector_at subst_weightedCoordinate subst_weightedVector)
open GaussianRationalFubini (columnBody column_entry rowBody row_entry)
open RationalFiniteFubini (column row)
open TerminalJetChain (first first_at second second_at)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalModelInstances (all_iff)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem source_column_agrees (g : Generated M x) (P b l : PTm 1)
    (A : PTm 2) (s d j : PTm 1) (hp : prime a.p ∈ theory M x)
    (hl : lt l a.degree ∈ theory M x) :
    agreesAt a.p (succ P) (a.retainedCoefficient P b l A s d j)
      (natCode (entry (sourceColumn a P b A s d j) l)) ∈ theory M x := by
  let L := a.retainedScalar P b l
  let R := readVector (samples a (succ P) b) l
  have nil : Uses (theory M x) [] := by simp [Uses]
  have ctx := prepend hp (prepend hl nil)
  have terms : Fm.all (lt (var 0) (Syn.shift a.fullWords) ⟶
      agreesAt (Syn.shift a.p) (Syn.shift (succ P))
        (inst2 L (var 0) (Syn.shift (var 0))) (inst2 R (var 0) (Syn.shift (var 0)))) ∈
      theory M x := by
    rw [all_iff g]
    simp only [Fm.subst_imp,subst_lt,subst_agreesAt,subst_inst2,Syn.subst_inst_shift,
      Syn.subst_var,Syn.inst_zero]
    intro v _
    change agreesAt a.p (succ P) (inst2 L v (var 0)) (inst2 R v (var 0)) ∈ theory M x
    apply close (maximal M x) ctx
    unfold R
    rw [read_vector_at,slot_inst]
    exact agree_congr (.eqRefl _) (samples_read a P b l v (item ctx 1)) (agree_self _ _ _ (item ctx 0))
  have use := prepend terms ctx
  exact close (maximal M x) use (agree_chain (item use 1)
    (agree_filling_column L R A s d a.p (succ P) a.fullWords j (var 0) (item use 1) (item use 0))
    (retained_projection a P b l A s d j (item use 1) (item use 2)))

#print axioms source_column_agrees

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorJet
