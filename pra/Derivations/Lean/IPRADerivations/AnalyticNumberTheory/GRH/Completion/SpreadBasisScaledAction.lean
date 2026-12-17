import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisColourColumns
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalScaleTests

/-! # Scalar twists of a common rational basis

Scale both the filling action and its coefficient substitution. A test
can use a different scalar at every prime. Only the product of the
two scalars is tested for integrality. -/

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

open GaussianRationalMetric (bounded)
open RationalActionScale (intertwine full_scale entries_scale integral_scaled)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral)
open RationalGaussianEmbedding (embed)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalPrimeValuation (nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {ℓ : PTm n}

def scaledBasis (S q c A s : PTm n) :=
  let D := cellDiagram S q c
  let d := columns S
  let b := retainedFillingCount D d
  classBasis D d (onMarked D d (scaleMat s (action D (byColour S A) d) b b))

def scaledBound (S q c J K : PTm n) :=
  let b := retainedFillingCount (cellDiagram S q c) (columns S)
  let H := b * (K * pw (q * J) (heightTotal S c) * pw q (heightTotal S c))
  natCode (b * (H * H))

ipra_subst scaledBasis [subst_classBasis,subst_onMarked,subst_scaleMat,subst_action,
  subst_byColour,subst_cellDiagram,subst_columns,subst_retainedFillingCount]
ipra_subst scaledBound [GaussianRationalSyntheticBounds.subst_natCode,subst_retainedFillingCount,
  subst_cellDiagram,subst_columns,subst_heightTotal]

theorem scaled_substitution (D d E M s : PTm n) (h : Γ ⊢[PRAAx] substitutes D d E M) :
    let b := retainedFillingCount D d
    let u := width D d
    Γ ⊢[PRAAx] substitutes D d (scaleMat s E b b) (scaleMat s M u u) :=
  intertwine s h

variable (S q c A J s K : PTm n) (hc : Γ ⊢[PRAAx] lt c (tableSize S))
  (ht : Γ ⊢[PRAAx] le one (length (familyAt S q c)))

include hc ht

theorem short_scaled_action (L r : PTm n) (hp : Γ ⊢[PRAAx] prime ℓ) :
    let D := cellDiagram S q c
    let d := columns S
    let k := count D d
    let b := retainedFillingCount D d
    let Y := byColour S A
    let B := scaledBasis S q c A s
    (Γ ⊢[PRAAx] independent D Y d) →
    (Γ ⊢[PRAAx] small D Y d J) →
    (Γ ⊢[PRAAx] nonzero s) →
    (Γ ⊢[PRAAx] bounded (embed s) K one) →
    (Γ ⊢[PRAAx] integralRect ℓ (matMul L (scaleMat s (action D Y d) b b) r b b) r b) →
    (Γ ⊢[PRAAx] fullColumns B k k ⋏ columnCap (metric D d) B k k (scaledBound S q c J K) ⋏
      integralRect ℓ (matMul (matMul L (selected D d) r b k) B r k k) r k) := by
  intro D d k b Y B rank bound hs size localTest
  have h := fibre_action S q c hc ht Y J rank bound
  have sub := scaled_substitution D d _ _ s (colour_substitution S q c A hc ht)
  exact short_of_substitution S q c _ _ hc ht _ L r hp sub
    (full_scale hs h.andE₁) (entries_scale size h.andE₂) localTest

/-- The tested matrix and the basis use independent product scalars.
The basis and the cap are fixed before the local data are supplied. -/
theorem short_scaled_basis (C t : PTm n) (hp : Γ ⊢[PRAAx] prime ℓ) :
    let D := cellDiagram S q c
    let d := columns S
    let k := count D d
    let b := retainedFillingCount D d
    let Y := byColour S A
    let B := scaledBasis S q c A s
    let L := matMul (scaleMat t (action D C d) b b) (selected D d) b b k
    (Γ ⊢[PRAAx] independent D Y d) →
    (Γ ⊢[PRAAx] small D Y d J) →
    (Γ ⊢[PRAAx] nonzero s) →
    (Γ ⊢[PRAAx] bounded (embed s) K one) →
    (Γ ⊢[PRAAx] integralInputs ℓ D (product D C Y d) d) →
    (Γ ⊢[PRAAx] integral ℓ (multiply t s)) →
    (Γ ⊢[PRAAx] fullColumns B k k ⋏ columnCap (metric D d) B k k (scaledBound S q c J K) ⋏
      integralRect ℓ (matMul L B b k k) b k) := by
  intro D d k b Y B L rank bound hs size localTest pair
  have h := integral_product D C Y d hp (occupied_valid S q c hc ht) localTest
  exact short_scaled_action S q c A J s K hc ht _ b hp rank bound hs size
    (integral_scaled hp pair h)

#print axioms scaled_substitution
#print axioms short_scaled_action
#print axioms short_scaled_basis

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
