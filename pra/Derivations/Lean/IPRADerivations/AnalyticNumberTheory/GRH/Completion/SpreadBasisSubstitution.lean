import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisClassAction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalInvariantCost

/-! An action on the filling rows can be checked on the original
polynomial coefficients. A substitution on the full list determines
the coordinate action. No coordinate inverse is supplied. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalSyntheticBounds (natCode)
open RationalEmbeddedLength (entries)
open RationalFullRankSolver (fullColumns leftInverse)
open RationalIndependentColumns (columnCap)
open RationalIntegralBlocks (integral_of_integer)
open RationalInvariantSubspace (coordinateMap subst_coordinateMap coordinate_section
  invariant_of_substitution substitution_cost)
open RationalLocalClearing (clearCost)
open RationalMatrixAlgebra
open SourceCoefficientReductionCellDiagram (cellDiagram)
open SourceCoefficientReductionPivotMember (heightTotal)
open TerminalFillingProductAction (retainedFillingCount subst_retainedFillingCount)
open TerminalSourceFamilyTable (familyAt tableSize columns)
open TerminalReferenceGram (count selected subst_count subst_selected full_of_cell)

variable {n : ℕ} {Γ : List (Fm PTm n)} {ℓ : PTm n}

def onMarked (D d E : PTm n) :=
  coordinateMap (selected D d) E (retainedFillingCount D d) (count D d)

def substitutes (D d E M : PTm n) :=
  let b := retainedFillingCount D d
  let s := width D d
  matEq (matMul E (image D d) b b s) (matMul (image D d) M b s s) b s

ipra_subst onMarked [subst_coordinateMap,subst_selected,subst_retainedFillingCount,subst_count]
ipra_subst substitutes [subst_matEq,subst_matMul,subst_image,subst_retainedFillingCount,subst_width]

variable (S q c E M : PTm n) (hc : Γ ⊢[PRAAx] lt c (tableSize S))
  (ht : Γ ⊢[PRAAx] le one (length (familyAt S q c)))

include hc ht

theorem marked_cost (hp : Γ ⊢[PRAAx] prime ℓ)
    (act : Γ ⊢[PRAAx] substitutes (cellDiagram S q c) (columns S) E M) :
    let D := cellDiagram S q c
    let d := columns S
    let k := count D d
    let s := width D d
    Γ ⊢[PRAAx] le (clearCost ℓ (onMarked D d E) k k) (clearCost ℓ M s s) := by
  intro D d k s
  have hf : Γ ⊢[PRAAx] fullColumns (selected D d) (retainedFillingCount D d) k :=
    (full_of_cell S q c hc ht).andE₂.andE₂
  exact substitution_cost hf (section_identity D d (search_of_entry S q c hc ht)) act hp
    (integral_of_integer hp (generators_integer D d)) (integral_of_integer hp (section_integer D d))

theorem short_of_substitution (J L r : PTm n) (hp : Γ ⊢[PRAAx] prime ℓ)
    (act : Γ ⊢[PRAAx] substitutes (cellDiagram S q c) (columns S) E M) :
    let D := cellDiagram S q c
    let d := columns S
    let k := count D d
    let b := retainedFillingCount D d
    let B := classBasis D d (onMarked D d E)
    let H := b*(J*pw q (heightTotal S c))
    (Γ ⊢[PRAAx] fullColumns E b b) →
    (Γ ⊢[PRAAx] entries E b b J) →
    (Γ ⊢[PRAAx] integralRect ℓ (matMul L E r b b) r b) →
    (Γ ⊢[PRAAx] fullColumns B k k ⋏ columnCap (metric D d) B k k (natCode (b*(H*H))) ⋏
      integralRect ℓ (matMul (matMul L (selected D d) r b k) B r k k) r k) := by
  intro D d k b B H he small localTest
  have hf : Γ ⊢[PRAAx] fullColumns (selected D d) b k := (full_of_cell S q c hc ht).andE₂.andE₂
  have hw := generators_span D d (search_of_entry S q c hc ht)
  have a := coordinate_section hf he (invariant_of_substitution hf hw act)
  exact short_class_basis S q c (onMarked D d E) (onMarked D d (leftInverse E b b)) E J L r
    hc ht hp a.andE₁ a.andE₂ small localTest

#print axioms marked_cost
#print axioms short_of_substitution

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
