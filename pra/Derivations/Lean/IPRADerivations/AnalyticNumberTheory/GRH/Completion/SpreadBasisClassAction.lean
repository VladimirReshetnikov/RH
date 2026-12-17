import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisRationalSquare
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisIntegralSection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicSpanning
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEmbeddedProduct

/-! Class-dependent changes of the marked columns.

The action A on coordinates and the action E on all fillings must
intertwine. The length estimate uses the entries of E. A local test
L may have denominators, as may E itself. Only L E is tested for
integrality. Neither L nor the prime enters the selection of columns. -/

set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalRowIndependence (transpose)
open GaussianRationalSyntheticBounds (natCode)
open RationalEmbeddedLength (entries cap_transport integral_transport)
open RationalFullRankSolver (fullColumns full_of_right_inverse factor_through_rows)
open RationalIndependentColumns (spanningBasis subst_spanningBasis spanning_basis columnCap)
open RationalIntegralBlocks (integral_of_integer)
open RationalLocalClearing (clearCost)
open RationalLocalOptimalCarry (clearCost_congr_matEq)
open RationalMatrixAlgebra
open SourceCoefficientReductionCellDiagram (cellDiagram)
open SourceCoefficientReductionSearch (searchResult)
open SourceCoefficientReductionPivotMember (heightTotal)
open TerminalFillingProductAction (retainedFillingCount)
open TerminalSourceFamilyTable (familyAt tableSize columns)
open TerminalReferenceGram (count selected subst_count)

variable {n : ℕ} {Γ : List (Fm PTm n)} {ℓ : PTm n}

def acted (D d A : PTm n) := matMul A (generators D d) (count D d) (count D d) (width D d)
def classBasis (D d A : PTm n) := spanningBasis (acted D d A) (count D d) (width D d)

ipra_subst acted [subst_matMul,subst_generators,subst_count,subst_width]
ipra_subst classBasis [subst_spanningBasis,subst_acted,subst_count,subst_width]

theorem acted_span (D d A R : PTm n) (hs : Γ ⊢[PRAAx] searchResult D d)
    (inv : Γ ⊢[PRAAx] matEq (matMul A R (count D d) (count D d) (count D d))
      (identityMat (count D d)) (count D d) (count D d)) :
    let k := count D d
    let s := width D d
    Γ ⊢[PRAAx] fullColumns (transpose (acted D d A) k s) s k :=
  full_of_right_inverse (factor_through_rows (generators_span D d hs) inv)

theorem acted_cost (D d A L r : PTm n) (hs : Γ ⊢[PRAAx] searchResult D d)
    (hp : Γ ⊢[PRAAx] prime ℓ) :
    let k := count D d
    let s := width D d
    Γ ⊢[PRAAx] clearCost ℓ (matMul L (acted D d A) r k s) r s ≐
      clearCost ℓ (matMul L A r k k) r k :=
  (clearCost_congr_matEq _ _ _ _ _ hp
    (matEq_symm (matMul_assoc L A (generators D d) r (count D d) (count D d) (width D d)))).eqTrans
      (generators_cost D d _ r hs hp)

theorem short_class_basis (S q c A R E J L r : PTm n)
    (hc : Γ ⊢[PRAAx] lt c (tableSize S)) (ht : Γ ⊢[PRAAx] le one (length (familyAt S q c)))
    (hp : Γ ⊢[PRAAx] prime ℓ) :
    let D := cellDiagram S q c
    let d := columns S
    let k := count D d
    let b := retainedFillingCount D d
    let F := selected D d
    let B := classBasis D d A
    let H := b*(J*pw q (heightTotal S c))
    (Γ ⊢[PRAAx] matEq (matMul A R k k k) (identityMat k) k k) →
    (Γ ⊢[PRAAx] matEq (matMul F A b k k) (matMul E F b b k) b k) →
    (Γ ⊢[PRAAx] entries E b b J) →
    (Γ ⊢[PRAAx] integralRect ℓ (matMul L E r b b) r b) →
    (Γ ⊢[PRAAx] fullColumns B k k ⋏ columnCap (metric D d) B k k (natCode (b*(H*H))) ⋏
      integralRect ℓ (matMul (matMul L F r b k) B r k k) r k) := by
  intro D d k b F B H inv eq small localTest
  have span := acted_span D d A R (search_of_entry S q c hc ht) inv
  have cap := cap_transport eq small (image_bounds S q c hc ht)
  have int := integral_transport eq hp localTest (integral_of_integer hp (image_integer D d))
  exact spanning_basis span cap hp int

#print axioms acted_cost
#print axioms short_class_basis

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
