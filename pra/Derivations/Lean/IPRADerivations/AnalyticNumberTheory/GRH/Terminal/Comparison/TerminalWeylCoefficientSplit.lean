import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalFullRowInverse
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianValueRows
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminant
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.RewriteTactics

/-!
# Coefficient marking of the terminal filling matrix

The columns of the filling map are coordinates in a presented basis of
minor products. Read them by the rank computation on the basis
coefficient rows. The opposite map has entries given by minors of the
identity on the chosen and increasing fillings. The reverse coefficient
expansion suffices to certify that this map is a left inverse.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeylCoefficientSplit

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde
  (table subst_table table_lookup delta subst_delta)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFullRowInverse (inverse subst_inverse inverse_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalRightMapComposition (right_map_assoc_at)
open LeanProofs.IPRA.Analysis.GaussianRationalRightInverseRank (identityCells identityRow)
open LeanProofs.IPRA.Analysis.GaussianRationalRowIndependence (transpose)
open LeanProofs.IPRA.Analysis.GaussianRationalRankNullityCriterion (rank)
open LeanProofs.IPRA.Analysis.GaussianRationalRowElimination (shape)
open TerminalFillingValueRows (valueRows value_rows_rank)
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminant (scalarDet subst_scalarDet)
open LeanProofs.IPRA.Analysis.GaussianRationalFiniteProduct (qprod subst_qprod)
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums (scalarDot subst_scalarData scalar_body_at)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticCoefficientValues (qmul_recode_left)
open LeanProofs.IPRA.Analysis.GaussianTranslatedNonconstant (recode subst_recode recode_eq)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (delta_canonical)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def identityMinorBody : PTm 3 :=
  delta (entry (fstT (var 2)) (var 0)) (entry (sndT (var 2)) (var 1))

/-- The submatrix of the identity selected by the two ordered row lists. -/
def identityMinorTable (P Q h : PTm n) : PTm n :=
  table identityMinorBody h h (pairT P Q)

ipra_subst identityMinorTable [subst_table,subst_pairT]

theorem identity_minor_lookup (P Q h i j : PTm n) (hi : Γ ⊢[PRAAx] lt i h)
    (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] cell (identityMinorTable P Q h) i j ≐ delta (entry P i) (entry Q j) := by
  ipra_rw [table_lookup identityMinorBody h h (pairT P Q) i j hi hj]
  ipra_congr (delta (entry (var 0) (var 1)) (entry (var 2) (var 3)) : PTm 4)
    with [fst_pair P Q, .eqRefl i, snd_pair P Q, .eqRefl j]
    using [identityMinorBody, subst_delta, subst_entry]

/-- The actual identity minor selected by the two ordered row lists.
A column in a chosen marking may use an arbitrary row order. -/
def identityMinor (P Q h : PTm n) : PTm n :=
  scalarDet (identityMinorTable P Q h) h

ipra_subst identityMinor [subst_scalarDet,subst_identityMinorTable]

def identityFillingBody : PTm 2 :=
  identityMinor
    (entry (fstT (var 1)) (var 0))
    (entry (fstT (sndT (var 1))) (var 0))
    (entry (sndT (sndT (var 1))) (var 0))

/-- The original product over the stated column heights of the diagram. -/
def identityFilling (P Q H d : PTm n) : PTm n :=
  qprod identityFillingBody d (pairT P (pairT Q H))

ipra_subst identityFilling [subst_qprod,subst_pairT]

theorem identity_filling_body_at (P Q H k : PTm n) :
    Γ ⊢[PRAAx] inst2 identityFillingBody k (pairT P (pairT Q H)) ≐
      identityMinor (entry P k) (entry Q k) (entry H k) := by
  have tail := snd_pair (Γ := Γ) P (pairT Q H)
  ipra_congr (identityMinor (entry (var 0) (var 3)) (entry (var 1) (var 3)) (entry (var 2) (var 3)) : PTm 4)
    with [fst_pair P (pairT Q H), tail.fstE, tail.sndE, .eqRefl k]
    using [identityFillingBody, inst2, subst_identityMinor, subst_entry]

private def splittingBody : PTm 3 :=
  identityFilling
    (entry (fstT (var 2)) (var 0))
    (entry (fstT (sndT (var 2))) (var 1))
    (fstT (sndT (sndT (var 2))))
    (sndT (sndT (sndT (var 2))))

/-- The literal identity action from the increasing fillings to the chosen fillings. -/
def splitting (P Q H d N b : PTm n) : PTm n :=
  table splittingBody N b (pairT P (pairT Q (pairT H d)))

ipra_subst splitting [subst_table,subst_pairT]

theorem splitting_at (P Q H d N b i j : PTm n) (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] lt j b) :
    Γ ⊢[PRAAx] cell (splitting P Q H d N b) i j ≐
      identityFilling (entry P i) (entry Q j) H d := by
  ipra_rw [table_lookup splittingBody N b (pairT P (pairT Q (pairT H d))) i j hi hj]
  have tail := snd_pair (Γ := Γ) P (pairT Q (pairT H d))
  have shape := tail.sndE
  ipra_congr (identityFilling (entry (var 0) (var 1)) (entry (var 2) (var 3)) (var 4) (var 5) : PTm 6)
    with [fst_pair P (pairT Q (pairT H d)), .eqRefl i, tail.fstE, .eqRefl j, shape.fstE, shape.sndE]
    using [splittingBody, subst_identityFilling, subst_entry]

/-- Coefficient readout of all increasing filling polynomials in the selected basis. -/
def fillingCoordinates (M B b N L : PTm n) : PTm n := rightMap M (inverse B N L) b L N

ipra_subst fillingCoordinates [subst_rightMap,subst_inverse]

def equalRow (A B L i : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift L) ⟶
    recode (cell (Syn.shift A) (Syn.shift i) (var 0)) ≐ recode (cell (Syn.shift B) (Syn.shift i) (var 0)))

/-- The two coefficient tables represent the same coefficients at every retained entry. -/
def coefficientAgreement (A B N L : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ equalRow (Syn.shift A) (Syn.shift B) (Syn.shift L) (var 0))

ipra_subst equalRow [Syn.subst_shift,Syn.shift_subst,subst_recode,subst_cell]
ipra_subst coefficientAgreement [Syn.subst_shift,Syn.shift_subst,subst_equalRow]

theorem agreement_at (A B N L i j : PTm n) (h : Γ ⊢[PRAAx] coefficientAgreement A B N L)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j L) :
    Γ ⊢[PRAAx] recode (cell A i j) ≐ recode (cell B i j) := by
  have hr : Γ ⊢[PRAAx] equalRow A B L i := by
    ipra_elim h at i with [hi] using [coefficientAgreement]
  ipra_elim hr at j with [hj] using [equalRow]

theorem dot_agreement (A B U N L i j : PTm n) (h : Γ ⊢[PRAAx] coefficientAgreement A B N L)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] scalarDot A U L i j ≐ scalarDot B U L i j := by
  unfold scalarDot
  refine LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hin] with [hs := h, hi] using [subst_coefficientAgreement, subst_scalarData]
  ipra_rw [scalar_body_at, scalar_body_at, ← qmul_recode_left,
    agreement_at _ _ _ _ _ _ hs hi hin, qmul_recode_left]

/-- A table that expands every filling polynomial into the basis has the same
entries as the computed filling coordinates. -/
theorem coordinate_readback (F M B b N L i j : PTm n)
    (hRank : Γ ⊢[PRAAx] rank (transpose B N L) L N ≐ N)
    (h : Γ ⊢[PRAAx] coefficientAgreement (rightMap F B b N L) M b L)
    (hi : Γ ⊢[PRAAx] lt i b) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (fillingCoordinates M B b N L) i j ≐ recode (cell F i j) := by
  let U := inverse B N L
  let Y := rightMap F B b N L
  dsimp only [fillingCoordinates]
  exact (right_map_cell M U b L N i j hi hj).eqTrans
    ((dot_agreement Y M U b L i j h hi).eqSymm.eqTrans
      ((right_map_cell Y U b L N i j hi hj).eqSymm.eqTrans
        (LeanProofs.IPRA.Analysis.GaussianRationalFullRowInverse.multiply_inverse_right_at
          F B b N L i j hRank hi hj)))

/-- The reverse coefficient expansion makes the displayed action a left inverse.
The basis rank is computed from its original coefficient table. -/
theorem coefficient_split (S M B b N L : PTm n)
    (hRank : Γ ⊢[PRAAx] rank (transpose B N L) L N ≐ N)
    (h : Γ ⊢[PRAAx] coefficientAgreement (rightMap S M N b L) B N L) :
    Γ ⊢[PRAAx] identityCells (rightMap S (fillingCoordinates M B b N L) N b N) N := by
  unfold identityCells identityRow
  ipra_enter [hi, hj] with [hRank, h] using
    [LeanProofs.IPRA.Analysis.GaussianRationalRowIndependence.subst_transpose,
     LeanProofs.IPRA.Analysis.GaussianRationalRankNullityCriterion.subst_rank,
     subst_coefficientAgreement, subst_rightMap, subst_recode, subst_cell,
     subst_fillingCoordinates, fillingCoordinates, subst_inverse, subst_delta]
  ipra_rw [← right_map_assoc_at _ _ _ _ _ _ _ _ _ hi hj,
    right_map_cell _ _ _ _ _ _ _ hi hj, dot_agreement _ _ _ _ _ _ _ h hi,
    ← right_map_cell _ _ _ _ _ _ _ hi hj, inverse_cell _ _ _ _ _ hRank hi hj,
    recode_eq _ (delta_canonical _ _)]

theorem coordinate_readback_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 8
    (rank (transpose (var 2) (var 4) (var 5)) (var 5) (var 4) ≐ var 4 ⟶
      coefficientAgreement (rightMap (var 0) (var 2) (var 3) (var 4) (var 5)) (var 1) (var 3) (var 5) ⟶
      lt (var 6) (var 3) ⟶ lt (var 7) (var 4) ⟶
      cell (fillingCoordinates (var 1) (var 2) (var 3) (var 4) (var 5)) (var 6) (var 7) ≐
        recode (cell (var 0) (var 6) (var 7))) :=
  closeUniv 8 (.impI (.impI (.impI (.impI (coordinate_readback _ _ _ _ _ _ _ _
    Prf.hyp1.wk.wk Prf.hyp1.wk Prf.hyp1 Prf.hyp0)))))

/-- The actual products of identity minors split the computed filling map
when the reverse expansion is checked on the original coefficient rows. -/
theorem identity_minor_split_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 9
    (rank (transpose (var 5) (var 6) (var 8)) (var 8) (var 6) ≐ var 6 ⟶
      coefficientAgreement (rightMap (splitting (var 0) (var 1) (var 2) (var 3) (var 6) (var 7))
        (var 4) (var 6) (var 7) (var 8)) (var 5) (var 6) (var 8) ⟶
      identityCells (rightMap (splitting (var 0) (var 1) (var 2) (var 3) (var 6) (var 7))
        (fillingCoordinates (var 4) (var 5) (var 7) (var 6) (var 8)) (var 6) (var 7) (var 6)) (var 6)) :=
  closeUniv 9 (.impI (.impI (coefficient_split _ _ _ _ _ _ Prf.hyp1 Prf.hyp0)))

/-- The computed value rows retain the marked rank using the original identity
minors and one reverse expansion check. -/
theorem value_rows_rank_of_coefficients_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 11
    (rank (transpose (var 5) (var 6) (var 8)) (var 8) (var 6) ≐ var 6 ⟶
      coefficientAgreement (rightMap (splitting (var 0) (var 1) (var 2) (var 3) (var 6) (var 7))
        (var 4) (var 6) (var 7) (var 8)) (var 5) (var 6) (var 8) ⟶
      shape (var 9) (var 6) (var 10) ⟶
      rank (valueRows (fillingCoordinates (var 4) (var 5) (var 7) (var 6) (var 8))
        (var 9) (var 7) (var 6) (var 10)) (var 7) (var 10) ≐ rank (var 9) (var 6) (var 10)) :=
  closeUniv 11 (.impI (.impI (.impI (value_rows_rank _ _ _ _ _ _ Prf.hyp0
    (coefficient_split _ _ _ _ _ _ Prf.hyp1.wk Prf.hyp1)))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeylCoefficientSplit
