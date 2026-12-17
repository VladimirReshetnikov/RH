import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisTwistedRank
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRowTransport
import IPRADerivations.Analysis.LinearAlgebra.Fillings.RationalFillingTransport

/-! # Transport between two classes in the marked coordinates

The same colour substitution acts on the selected columns in every
class. To test an arrow between classes, compare their local gauges
on each original fibre and take the ratio of the two weights. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 10500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open RationalArithmetic (multiply)
open RationalDivision (reciprocal)
open RationalDeterminantPrimeIntegral (integral)
open RationalDeterminantFamily (regular weight weight_nonzero)
open RationalFillingAction (independent scaled subst_scaled integralInputs product inverse
  change_eq change_integral)
open RationalFullRankSolver (fullColumns leftInverse)
open RationalInvariantSubspace (coordinate_intertwine invariant_of_substitution)
open RationalLocalLattice (rowBasis subst_rowBasis restricted_transport)
open RationalMatrixAlgebra
open SourceCoefficientReductionCellDiagram (cellDiagram subst_cellDiagram)
open TerminalFillingProductAction (retainedFillingCount subst_retainedFillingCount)
open TerminalReferenceGram (count subst_count selected full_of_cell)
open TerminalSourceFamilyTable (familyAt tableSize columns subst_columns)
open FibreLabel (byColour subst_byColour)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : PTm n}

def transfer (S q c A s : PTm n) :=
  let D := cellDiagram S q c
  let d := columns S
  onMarked D d (scaled D d (byColour S A) s)

def testCoordinates (p D d C T m N : PTm n) :=
  rowBasis p (twistedTest D d C T m N) (retainedFillingCount D d) (count D d)

ipra_subst transfer [subst_onMarked,subst_scaled,subst_byColour,subst_cellDiagram,subst_columns]
ipra_subst testCoordinates [subst_rowBasis,subst_twistedTest,subst_retainedFillingCount,subst_count]

variable (S q c : PTm n) (hc : Γ ⊢[PRAAx] lt c (tableSize S))
  (ht : Γ ⊢[PRAAx] le one (length (familyAt S q c)))

include hc ht

theorem transfer_action (A s : PTm n) :
    let D := cellDiagram S q c
    let d := columns S
    let b := retainedFillingCount D d
    let k := count D d
    Γ ⊢[PRAAx] matEq (matMul (selected D d) (transfer S q c A s) b k k)
      (matMul (scaled D d (byColour S A) s) (selected D d) b b k) b k := by
  intro D d b k
  have hf : Γ ⊢[PRAAx] fullColumns (selected D d) b k := (full_of_cell S q c hc ht).andE₂.andE₂
  have hw := generators_span D d (search_of_entry S q c hc ht)
  have sub := scaled_substitution D d _ _ s (colour_substitution S q c A hc ht)
  exact coordinate_intertwine (invariant_of_substitution hf hw sub)

theorem class_transport (A s C T G H m N : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    let D := cellDiagram S q c
    let d := columns S
    let k := count D d
    let F := testCoordinates p D d C T m N
    let L := testCoordinates p D d G H m N
    (Γ ⊢[PRAAx] independent D C d) → (Γ ⊢[PRAAx] regular T m N) →
    (Γ ⊢[PRAAx] independent D G d) → (Γ ⊢[PRAAx] regular H m N) →
    (Γ ⊢[PRAAx] integralInputs p D (product D (product D C (byColour S A) d) (inverse D G d) d) d) →
    (Γ ⊢[PRAAx] integral p (multiply (multiply (weight T m N) s) (reciprocal (weight H m N)))) →
    (Γ ⊢[PRAAx] integralRect p
      (matMul (matMul F (transfer S q c A s) k k k) (leftInverse L k k) k k k) k k) := by
  intro D d k F L rc rt rg rh fibres ratio
  have hd := occupied_valid S q c hc ht
  have a := twisted_test_full S q c C T m N hc ht rc rt
  have b := twisted_test_full S q c G H m N hc ht rg rh
  have eq := change_eq C (byColour S A) (weight T m N) s hd rg (weight_nonzero rh)
  exact restricted_transport hp a b (transfer_action S q c hc ht A s) eq
    (change_integral hp hd fibres ratio)

#print axioms transfer_action
#print axioms class_transport

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
