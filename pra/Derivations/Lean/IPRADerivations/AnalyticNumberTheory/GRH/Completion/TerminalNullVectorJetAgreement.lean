import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorJetRetained

/-! Use one vector equality for all coordinate tests of a column.
The common shift is applied modulo the column precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1480000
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
open HeckeColengthResidueSums (scalarVector scalar_vector_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem shifted (p k F c t v l : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hl : Γ ⊢[PRAAx] lt l F)
    (h : Γ ⊢[PRAAx] agreesAt p k t (natCode (entry v l))) :
    Γ ⊢[PRAAx] agreesAt p k (multiply (natCode c) t)
      (natCode (entry (scalarVector (pw p k) F c v) l)) := by
  refine agree_chain hp (agree_congr (.eqRefl _) (natCode_multiply _ _)
    (agree_integral_factor hp (nat_integral _ _ hp) h)) ?_
  exact reverse_agreement hp (agree_congr (natCode_congr (scalar_vector_at _ _ _ _ _ hl).eqSymm)
    (.eqRefl _) (agree_remainder _ _ _ hp))

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def columns (Ω : Set (Fm PTm 1)) (P b S V r : PTm 1) (A : PTm 2) (s : PTm 1)
    (B : PTm 3) (J c : PTm 1) : Prop :=
  ∀ j : PTm 1, lt j J ∈ Ω →
    (scalarVector (pw a.p (succ P)) a.degree c
      (sourceColumn a P b A s (traceHeightSum V r r) j) ≐
        slotColumn a.p (succ P) a.degree b S V r B j) ∈ Ω

theorem column_accuracy (g : Generated M x) (P b l S V r : PTm 1) (A : PTm 2)
    (s : PTm 1) (B : PTm 3) (J c : PTm 1)
    (hp : prime a.p ∈ theory M x) (hl : lt l a.degree ∈ theory M x)
    (cols : columns a (theory M x) P b S V r A s B J c) :
    a.ordinaryAccuracy (theory M x) P b l S V r A s (project B l) J c := by
  intro j hj
  have ctx := prepend hp (prepend hl (prepend (cols j hj)
    (prepend (source_column_agrees a g P b l A s (traceHeightSum V r r) j hp hl)
      (by simp [Uses] : Uses (theory M x) []))))
  apply close (maximal M x) ctx
  have col := slot_column_agrees a.p (succ P) a.degree b S V r B j l (item ctx 0) (item ctx 1)
  refine agree_chain (item ctx 0) ?_ (reverse_agreement (item ctx 0) col)
  exact agree_congr (.eqRefl _) (natCode_congr (entry_congr (item ctx 2) (.eqRefl l)))
    (shifted _ _ _ _ _ _ _ (item ctx 0) (item ctx 1) (item ctx 3))

#print axioms shifted
#print axioms column_accuracy

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorJet
