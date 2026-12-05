import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithNextSourceReadback
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithBasisTransport

/-! Read each emitted row of the actual square source projection from
the corresponding pivot row of that stage's effective basis transform. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithEmittedProjection

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthCarryCoefficientSum (dotData subst_dotData dotBody dot_body_at)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPivotMatrix (subst_pivotMatrix subst_sourceColumn)
open HeckeColengthResidueAlgebra (productVector)
open HeckeColengthResidueMatrixProduct (residueMatrixProductRect subst_residueMatrixProductRect residue_matrix_product_rect_at)
open HeckeColengthSmithBasisPrefix (smithBasisPrefix smithEmittedBasis smithEmittedBasisRow
  smithBasisPivotRow smithBasisPivotColumn smith_emitted_basis_at)
open HeckeColengthSmithElimination (smithElimination smithStateField)
open HeckeColengthSmithEliminationWidth (smith_elimination_width smith_elimination_width_succ)
open HeckeColengthSmithMatrixMinimum (smithMatrixCells smith_matrix_minimum_position)
open HeckeColengthSmithNextSourceReadback (smith_pivot_ordinals_at_width)
open HeckeColengthSmithRowMatrix (smithRowMatrix)
open HeckeColengthSourceMinimum (minimumValuationPosition)

set_option autoImplicit false
set_option maxHeartbeats 850000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Equal coefficient rows give equal projected entries even when the
two occurrences of that coefficient row have different row indices. -/
theorem residue_matrix_product_rect_agrees_at_row (P C X Y A n N i r j l : PTm k)
    (hQ : Γ ⊢[PRAAx] le one (modulus P)) (hi : Γ ⊢[PRAAx] lt i n) (hr : Γ ⊢[PRAAx] lt r n)
    (hj : Γ ⊢[PRAAx] lt j N) (hl : Γ ⊢[PRAAx] lt l (width P))
    (same : Γ ⊢[PRAAx] entry X i ≐ entry Y r) :
    Γ ⊢[PRAAx] entry (cell (residueMatrixProductRect P C X A n N) i j) l ≐
      entry (cell (residueMatrixProductRect P C Y A n N) r j) l := by
  refine (residue_matrix_product_rect_at P C X A n N i j l hi hj hl).eqTrans
    (Prf.eqTrans ?_ (residue_matrix_product_rect_at P C Y A n N r j l hr hj hl).eqSymm)
  refine rem_sum_congr dotBody dotBody (dotData P C X A i j l) (dotData P C Y A r j l) n
    (Common.pos_of_one_le hQ) ?_
  ipra_enter [hs] with [same] using [modulus]
  refine congrAp2 remF ((dot_body_at _ _ _ _ _ _ (var 0) _).eqTrans
    ((entry_congr ?_ (.eqRefl _)).eqTrans (dot_body_at _ _ _ _ _ _ (var 0) _).eqSymm)) (.eqRefl _)
  ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl (modulus (Syn.shift P)), .eqRefl (productTable (Syn.shift P) (Syn.shift C)),
      .eqRefl (width (Syn.shift P)), entry_congr same (.eqRefl (var 0)), .eqRefl (cell (Syn.shift A) (var 0) (Syn.shift j))]
    using [Syn.shift, cell]

/-- Read the emitted basis at its actual pivot row, with current
active width exposed as a successor. -/
theorem smith_emitted_basis_row_readback (P C p H A n U t : PTm k) (live : Γ ⊢[PRAAx] lt t n) :
    let state := smithElimination P C p H A n U t
    let B := smithBasisPrefix P C p H A n U t
    let M := smithStateField state 0
    let m := pred (smithStateField state 1)
    let w := succ m
    let d := width P
    let a := quo (minimumValuationPosition p H d (smithMatrixCells M w) (w*w)) d
    let r := quo a w
    let c := rem a w
    let L := smithRowMatrix P C M r c w
    Γ ⊢[PRAAx] entry (smithEmittedBasis P C p H A n U) t ≐ entry (residueMatrixProductRect P C L B w n) r := by
  intro state B M m w d a r c L
  let w₀ := smithStateField state 1
  have box := smith_elimination_width_succ P C p H A n U t live
  have ord := smith_pivot_ordinals_at_width P p H state w box
  refine (smith_emitted_basis_at P C p H A n U t live).eqTrans ?_
  change Γ ⊢[PRAAx] entry (residueMatrixProductRect P C
    (smithRowMatrix P C M (smithBasisPivotRow P p H state) (smithBasisPivotColumn P p H state) w₀) B w₀ n)
      (smithBasisPivotRow P p H state) ≐ entry (residueMatrixProductRect P C L B w n) r
  unfold L
  ipra_congr (entry (residueMatrixProductRect (var 0) (var 1)
      (smithRowMatrix (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)) (var 6) (var 5) (var 7))
    (var 3) : PTm 8)
    with [.eqRefl P, .eqRefl C, .eqRefl M, ord.andE₁, ord.andE₂, box, .eqRefl B, .eqRefl n]
    using [smithRowMatrix, subst_pivotMatrix, subst_sourceColumn,
      ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ]

/-- Exact readback from the full emitted basis product to the individual
stage projection on the original square source. -/
theorem smith_emitted_projection_at (P C p H A n U t j l : PTm k)
    (hQ : Γ ⊢[PRAAx] le one (modulus P)) (hd : Γ ⊢[PRAAx] le one (width P))
    (live : Γ ⊢[PRAAx] lt t n) (hj : Γ ⊢[PRAAx] lt j n) (hl : Γ ⊢[PRAAx] lt l (width P)) :
    let state := smithElimination P C p H A n U t
    let B := smithBasisPrefix P C p H A n U t
    let M := smithStateField state 0
    let w := succ (pred (smithStateField state 1))
    let d := width P
    let a := quo (minimumValuationPosition p H d (smithMatrixCells M w) (w*w)) d
    let r := quo a w
    let c := rem a w
    let L := smithRowMatrix P C M r c w
    let E := smithEmittedBasis P C p H A n U
    let V := residueMatrixProductRect P C L B w n
    Γ ⊢[PRAAx] entry (cell (residueMatrixProductRect P C E A n n) t j) l ≐
      entry (cell (residueMatrixProductRect P C V A n n) r j) l := by
  intro state B M w d a r c L E V
  have eq := smith_elimination_width_succ P C p H A n U t live
  have widthBound := le_congr ((smith_elimination_width P C p H A n U t).eqSymm.eqTrans eq)
    (.eqRefl n) (monus_le n t)
  have rr := (smith_matrix_minimum_position p H d M w hd
    (Order.succ_le_succ (zero_le (pred (smithStateField state 1))))).andE₁
  exact residue_matrix_product_rect_agrees_at_row P C E V A n n t r j l hQ live
    (lt_of_lt_of_le rr widthBound) hj hl (smith_emitted_basis_row_readback P C p H A n U t live)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithEmittedProjection
