import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisScaledAction
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantFamily

/-! # Determinant twists of the rational short basis

The common basis uses one matrix per colour and a list of square
matrices for the scalar part of the weight. Each prime supplies a
test in each original fibre and a partner for each determinant.
The two lists of matrix products suffice to control the large test. -/

set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 10500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open RationalFullRankSolver (fullColumns)
open RationalFillingAction (action subst_action independent small product integralInputs)
open RationalIndependentColumns (columnCap)
open RationalMatrixAlgebra
open SourceCoefficientReductionCellDiagram (cellDiagram)
open TerminalFillingProductAction (retainedFillingCount subst_retainedFillingCount)
open TerminalSourceFamilyTable (familyAt tableSize columns)
open TerminalReferenceGram (count selected)
open FibreLabel (byColour)

open RationalDeterminantFamily (weight subst_weight regular boundedEntries paired
  weight_nonzero weight_bound weight_integral)
open RationalLocalInversion (scaleMat subst_scaleMat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {ℓ : PTm n}

def twistedBasis (S q c A X m N : PTm n) :=
  scaledBasis S q c A (weight X m N)

def twistedTest (D d C T m N : PTm n) :=
  let b := retainedFillingCount D d
  matMul (scaleMat (weight T m N) (action D C d) b b) (selected D d) b b (count D d)

ipra_subst twistedBasis [subst_scaledBasis,subst_weight]
ipra_subst twistedTest [subst_matMul,subst_scaleMat,subst_weight,subst_action,subst_retainedFillingCount,
  TerminalReferenceGram.subst_selected,TerminalReferenceGram.subst_count]

variable (S q c A X m N J : PTm n) (hc : Γ ⊢[PRAAx] lt c (tableSize S))
  (ht : Γ ⊢[PRAAx] le one (length (familyAt S q c)))

include hc ht

theorem short_twisted_basis (C T : PTm n) (hp : Γ ⊢[PRAAx] prime ℓ) :
    let D := cellDiagram S q c
    let d := columns S
    let k := count D d
    let b := retainedFillingCount D d
    let Y := byColour S A
    let B := twistedBasis S q c A X m N
    let L := twistedTest D d C T m N
    let K := pw (pw (m * J) m) N
    (Γ ⊢[PRAAx] independent D Y d) →
    (Γ ⊢[PRAAx] small D Y d J) →
    (Γ ⊢[PRAAx] regular X m N) →
    (Γ ⊢[PRAAx] boundedEntries X m N J) →
    (Γ ⊢[PRAAx] integralInputs ℓ D (product D C Y d) d) →
    (Γ ⊢[PRAAx] paired ℓ T X m N) →
    (Γ ⊢[PRAAx] fullColumns B k k ⋏ columnCap (metric D d) B k k (scaledBound S q c J K) ⋏
      integralRect ℓ (matMul L B b k k) b k) := by
  intro D d k b Y B L K rank bound reg size fibres dets
  exact short_scaled_basis S q c A J _ K hc ht C _ hp rank bound
    (weight_nonzero reg) (weight_bound size) fibres (weight_integral hp dets)

#print axioms short_twisted_basis

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
