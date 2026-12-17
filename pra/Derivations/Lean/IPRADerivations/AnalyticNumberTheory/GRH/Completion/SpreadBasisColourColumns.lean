import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisColourSubstitution
import IPRADerivations.Analysis.LinearAlgebra.Fillings.RationalFillingTests

/-! # A rational basis from a common choice in each colour

The basis and its length bound are determined before choosing a
prime or a local test. To check a prime, multiply the small matrices
in the original fibres. The local test and the common basis matrix
may both have denominators there. -/

set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 10500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalSyntheticBounds (natCode)
open RationalFullRankSolver (fullColumns)
open RationalFillingAction (action subst_action independent small product integralInputs integral_product)
open RationalIndependentColumns (columnCap)
open RationalMatrixAlgebra
open SourceCoefficientReductionCellDiagram (cellDiagram subst_cellDiagram)
open SourceCoefficientReductionPivotMember (heightTotal subst_heightTotal)
open TerminalFillingProductAction (retainedFillingCount subst_retainedFillingCount)
open TerminalSourceFamilyTable (familyAt tableSize columns subst_columns)
open TerminalReferenceGram (count selected)
open FibreLabel (byColour subst_byColour)

variable {n : ℕ} {Γ : List (Fm PTm n)} {ℓ : PTm n}

/-- The same square basis is used at every prime. -/
def colourBasis (S q c A : PTm n) :=
  let D := cellDiagram S q c
  let d := columns S
  classBasis D d (onMarked D d (action D (byColour S A) d))

def colourBound (S q c J : PTm n) :=
  let b := retainedFillingCount (cellDiagram S q c) (columns S)
  let H := b * (pw (q * J) (heightTotal S c) * pw q (heightTotal S c))
  natCode (b * (H * H))

ipra_subst colourBasis [subst_classBasis,subst_onMarked,subst_action,subst_byColour,subst_cellDiagram,subst_columns]
ipra_subst colourBound [GaussianRationalSyntheticBounds.subst_natCode,subst_retainedFillingCount,
  subst_cellDiagram,subst_columns,subst_heightTotal]

variable (S q c A J : PTm n) (hc : Γ ⊢[PRAAx] lt c (tableSize S))
  (ht : Γ ⊢[PRAAx] le one (length (familyAt S q c)))

include hc ht

theorem short_colour_basis (C : PTm n) (hp : Γ ⊢[PRAAx] prime ℓ) :
    let D := cellDiagram S q c
    let d := columns S
    let k := count D d
    let b := retainedFillingCount D d
    let Y := byColour S A
    let B := colourBasis S q c A
    let L := matMul (action D C d) (selected D d) b b k
    (Γ ⊢[PRAAx] independent D Y d) →
    (Γ ⊢[PRAAx] small D Y d J) →
    (Γ ⊢[PRAAx] integralInputs ℓ D (product D C Y d) d) →
    (Γ ⊢[PRAAx] fullColumns B k k ⋏ columnCap (metric D d) B k k (colourBound S q c J) ⋏
      integralRect ℓ (matMul L B b k k) b k) := by
  intro D d k b Y B L rank bound localTest
  have sub := colour_substitution S q c A hc ht
  have h := integral_product D C Y d hp (occupied_valid S q c hc ht) localTest
  exact short_of_fibre_action S q c hc ht Y _ J (action D C d) b hp rank bound sub h

theorem short_colour_tests (C R r : PTm n) (hp : Γ ⊢[PRAAx] prime ℓ) :
    let D := cellDiagram S q c
    let d := columns S
    let k := count D d
    let b := retainedFillingCount D d
    let Y := byColour S A
    let B := colourBasis S q c A
    let L := matMul R (action D C d) r b b
    (Γ ⊢[PRAAx] independent D Y d) →
    (Γ ⊢[PRAAx] small D Y d J) →
    (Γ ⊢[PRAAx] integralInputs ℓ D (product D C Y d) d) →
    (Γ ⊢[PRAAx] integralRect ℓ R r b) →
    (Γ ⊢[PRAAx] fullColumns B k k ⋏ columnCap (metric D d) B k k (colourBound S q c J) ⋏
      integralRect ℓ (matMul (matMul L (selected D d) r b k) B r k k) r k) := by
  intro D d k b Y B L rank bound localTest hr
  have sub := colour_substitution S q c A hc ht
  have h := RationalFillingAction.integral_tests D C Y d R r hp (occupied_valid S q c hc ht) localTest hr
  exact short_of_fibre_action S q c hc ht Y _ J L r hp rank bound sub h

#print axioms short_colour_basis
#print axioms short_colour_tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
