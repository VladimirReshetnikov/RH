import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingMarkedTransfer

/-! # Reconstruction in a certified marked basis

The reverse action on the interpolation grid recovers the marked rows.
Together with the forward certificate it shows that marking followed by
expansion fixes the flag subspace. This applies to every vector fixed by
the flag projection, without an integral lift through the flag table. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianCompletedVandermondeProduct (deltaColumn right_delta_dot)
open GaussianIntegerCells (canonicalCells_of_integerRect)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianTranslatedNonconstant (recode_eq)
open SpreadCodedMatrixAlgebra (canonicalCells subst_canonicalCells canonical_at rightMap_canonical)
open SpreadMatrixTrace (same row chain flip pre post assoc read)
open SpreadNeighborTraceReduction (presented)
open TerminalDiagramRadix (diagramRadix)
open TerminalFillingDiagramGrid (identityMatrix increasingPolynomials diagram_grid_expansion markedRowsValid)
open TerminalFillingDiagramRows (diagramPolynomials)
open TerminalFillingGridReverse (coefficient_reverse_of_grid)
open TerminalFillingPolynomialRows (commonHorizon coefficient_table_at)
open TerminalFillingProductAction (fillingValid retainedFillingCount subst_retainedFillingCount)
open TerminalIntegralCoefficientCertificate (certificateBit certificate_reflect diagramCertificateBit)
open TerminalReferenceGram (literal)
open TerminalWeylCoefficientSplit (coefficientAgreement subst_coefficientAgreement agreement_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y M B S U Z b N L k D P d H : PTm n}

private theorem agree_same (cx : Γ ⊢[PRAAx] canonicalCells X b L)
    (cy : Γ ⊢[PRAAx] canonicalCells Y b L) (h : Γ ⊢[PRAAx] coefficientAgreement X Y b L) :
    Γ ⊢[PRAAx] same X Y b L := by
  unfold same row
  ipra_enter [hi,hj] with [cx,cy,h] using [subst_canonicalCells,subst_coefficientAgreement,subst_cell]
  exact ipra_chain [← recode_eq _ (canonical_at cx hi hj),agreement_at _ _ _ _ _ _ h hi hj,
    recode_eq _ (canonical_at cy hi hj)]

theorem marked_fixes_coefficients (cert : Γ ⊢[PRAAx] certificateBit U Z M B b N L ≐ one)
    (rev : Γ ⊢[PRAAx] coefficientAgreement (rightMap S M N b L) B N L)
    (cm : Γ ⊢[PRAAx] canonicalCells M b L) (cb : Γ ⊢[PRAAx] canonicalCells B N L) :
    let F := RationalRowSpanGaussianEmbedding.matrix (literal Z b N) b N
    Γ ⊢[PRAAx] same (rightMap (rightMap F S b N b) M b b L) M b L := by
  have forward := ((certificate_reflect _ _ _ _ _ _ _).iffMp cert).andE₂
  have r := agree_same (rightMap_canonical _ _ _ _ _) cb rev
  have f := agree_same (rightMap_canonical _ _ _ _ _) cm forward
  exact ipra_chain chain [assoc _ _ _ _ _ _ _,pre _ _ r,post _ _ (marked_literal Z b N),f]

/-- Restrict the coefficient table of a sufficiently long buffer to its original width. -/
theorem flag_buffer_prefix (bound : Γ ⊢[PRAAx] le (flagDegree D d) H) :
    let b := retainedFillingCount D d
    let L := succ (flagDegree D d)
    let J := GaussianRectangularIdentity.inclusion (succ H) L
    Γ ⊢[PRAAx] same (rightMap (flagBuffer D d H) J b (succ H) L) (flagTable D d) b L := by
  dsimp only [same,row]
  ipra_enter [hi,hj] with [bound] using [subst_flagBuffer,subst_flagTable,subst_rightMap,
    subst_retainedFillingCount,subst_flagDegree,GaussianRectangularIdentity.subst_inclusion,subst_cell]
  ipra_scope [i,j] sh Δ shifting [D,d,H]
  have hl := lt_of_lt_of_le hj (Order.succ_le_succ bound)
  have c := canonical_at (canonicalCells_of_integerRect
    (coefficient_table_integer (Γ := Δ) (increasingPolynomials D' d') (diagramRadix D' d') d' _ H')) hi hl
  refine ipra_chain [right_map_cell _ _ _ _ _ _ _ hi hj,right_delta_dot _ _ _ _ _ hl ?_,recode_eq _ c,
    coefficient_table_at _ _ _ _ _ _ _ hi (Order.le_of_lt_succ hl),
    ← coefficient_table_at _ _ _ _ _ _ _ hi (Order.le_of_lt_succ hj)]
  unfold deltaColumn
  ipra_enter [hu] with [hj] using [GaussianRectangularIdentity.subst_inclusion,subst_cell]
  exact GaussianRectangularIdentity.lookup hu hj

private theorem fixes_projection (bound : Γ ⊢[PRAAx] le (flagDegree D d) H)
    (fixes : Γ ⊢[PRAAx] same
      (rightMap Y (flagBuffer D d H) (retainedFillingCount D d) (retainedFillingCount D d) (succ H))
      (flagBuffer D d H) (retainedFillingCount D d) (succ H)) :
    let b := retainedFillingCount D d
    Γ ⊢[PRAAx] same (rightMap Y (flagProjection D d) b b b) (flagProjection D d) b b := by
  let b := retainedFillingCount D d
  let L := succ (flagDegree D d)
  have e := flag_buffer_prefix bound
  have f : Γ ⊢[PRAAx] same (rightMap Y (flagTable D d) b b L) (flagTable D d) b L :=
    ipra_chain chain with flip [← pre Y b e,← assoc _ _ _ _ _ _ _,post _ _ fixes,e]
  have p := presented (Γ := Γ) (flagTable D d) b L
  exact ipra_chain chain with flip [pre Y b p,← assoc _ _ _ _ _ _ _,post _ _ f,← p]

theorem marked_fixes_projection (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hp : Γ ⊢[PRAAx] markedRowsValid D P d N)
    (cert : Γ ⊢[PRAAx] diagramCertificateBit D P (diagramRadix D d) d N U Z ≐ one) :
    let b := retainedFillingCount D d
    let F := RationalRowSpanGaussianEmbedding.matrix (literal Z b N) b N
    let S := identityMatrix D P d N
    Γ ⊢[PRAAx] same (rightMap (rightMap F S b N b) (flagProjection D d) b b b)
      (flagProjection D d) b b := by
  let b := retainedFillingCount D d
  let a := diagramRadix D d
  let M := increasingPolynomials D d
  let B := diagramPolynomials D P d N
  let H := commonHorizon M B a d b N
  have rev := coefficient_reverse_of_grid _ _ _ a d _ N (diagram_grid_expansion D P a d N hd hp)
  have e := marked_fixes_coefficients cert rev
    (canonicalCells_of_integerRect (coefficient_table_integer M a d b H))
    (canonicalCells_of_integerRect (coefficient_table_integer B a d N H))
  exact fixes_projection (D := D) (d := d) (H := H) (le_add_right _ _) e

theorem marked_reconstruction (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hp : Γ ⊢[PRAAx] markedRowsValid D P d N)
    (cert : Γ ⊢[PRAAx] diagramCertificateBit D P (diagramRadix D d) d N U Z ≐ one)
    (fixed : Γ ⊢[PRAAx] same (rightMap (flagProjection D d) X (retainedFillingCount D d)
      (retainedFillingCount D d) k) X (retainedFillingCount D d) k) :
    let b := retainedFillingCount D d
    let F := RationalRowSpanGaussianEmbedding.matrix (literal Z b N) b N
    Γ ⊢[PRAAx] same (rightMap F (rightMap (identityMatrix D P d N) X N b k) b N k) X b k := by
  have e := marked_fixes_projection hd hp cert
  exact ipra_chain chain with flip [← assoc _ _ _ _ _ _ _,← pre _ _ fixed,
    ← assoc _ _ _ _ _ _ _,post X k e,fixed]

#print axioms agree_same
#print axioms marked_fixes_coefficients
#print axioms flag_buffer_prefix
#print axioms fixes_projection
#print axioms marked_fixes_projection
#print axioms marked_reconstruction

end LeanProofs.IPRA.Analysis.GaussianFillingAction
