import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingPaddedCoefficients

/-!
# From the specialized reverse action to the Weyl coefficient identity

Use the same interpolation matrix for each filling row. Associativity
then sends the reverse action on the actual products of minors to the
reverse action on their original coefficient table.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingGridReverse

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalRowIndependence (transpose)
open GaussianRationalRowElimination (shape)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalRightMapComposition (right_map_assoc_at)
open GaussianRationalMatrixFiniteSums (scalarDot subst_scalarData scalar_body_at)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_right)
open GaussianTranslatedNonconstant (recode subst_recode recode_congr recode_eq)
open TerminalFillingPolynomialRows
  (coefficientTable commonHorizon degree_le_common_left degree_le_common_right bufferDegree)
open TerminalFillingPaddedCoefficients
  (fillingGrid interpolationMatrix coefficients_from_grid_at)
open TerminalFillingValueRows (valueRows value_rows_rank)
open TerminalWeylCoefficientSplit
  (coefficientAgreement subst_coefficientAgreement agreement_at dot_agreement coefficient_split
    splitting fillingCoordinates)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem right_dot_agreement (S A B R L i j : PTm n)
    (h : Γ ⊢[PRAAx] coefficientAgreement A B R L) (hj : Γ ⊢[PRAAx] lt j L) :
    Γ ⊢[PRAAx] scalarDot S A R i j ≐ scalarDot S B R i j := by
  have hs := h.shift; have hjs := hj.shift
  unfold scalarDot
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  simp [Fm.shift, Syn.shift] at hs hjs ⊢
  exact (scalar_body_at _ _ _ _ (var 0)).eqTrans ((qmul_recode_right _ _).eqSymm.eqTrans
    ((qmul_congr (.eqRefl _) (agreement_at _ _ _ _ (var 0) _ hs.wk Prf.hyp0 hjs.wk)).eqTrans
      ((qmul_recode_right _ _).eqTrans (scalar_body_at _ _ _ _ (var 0)).eqSymm)))

private def horizonBound (F b d count H : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift count) ⟶
    le (bufferDegree (TerminalFillingPolynomialProduct.fillingPolynomial
      (LeanProofs.IPRA.Foundations.MasterCertificate.entry (Syn.shift F) (var 0))
      (Syn.shift b) (Syn.shift d))) (Syn.shift H))

ipra_subst horizonBound [Syn.subst_shift,Syn.shift_subst,TerminalFillingPolynomialRows.subst_bufferDegree,
  TerminalFillingPolynomialProduct.subst_fillingPolynomial,LeanProofs.IPRA.Foundations.MasterCertificate.subst_entry]

private theorem bound_at (F b d count H i : PTm n) (h : Γ ⊢[PRAAx] horizonBound F b d count H)
    (hi : Γ ⊢[PRAAx] lt i count) :
    Γ ⊢[PRAAx] le (bufferDegree (TerminalFillingPolynomialProduct.fillingPolynomial
      (LeanProofs.IPRA.Foundations.MasterCertificate.entry F i) b d)) H :=
  .impE (by simpa using h.allE i) hi

private theorem common_bound_left (F B b d r s : PTm n) :
    Γ ⊢[PRAAx] horizonBound F b d r (commonHorizon F B b d r s) := by
  unfold horizonBound
  refine .allI (.impI ?_)
  simp [Syn.shift]
  exact degree_le_common_left _ _ _ _ _ _ (var 0) Prf.hyp0

private theorem common_bound_right (F B b d r s : PTm n) :
    Γ ⊢[PRAAx] horizonBound B b d s (commonHorizon F B b d r s) := by
  unfold horizonBound
  refine .allI (.impI ?_)
  simp [Syn.shift]
  exact degree_le_common_right _ _ _ _ _ _ (var 0) Prf.hyp0

private theorem reconstructed_table (F b d count H : PTm n)
    (h : Γ ⊢[PRAAx] horizonBound F b d count H) :
    Γ ⊢[PRAAx] coefficientAgreement (coefficientTable F b d count H)
      (rightMap (fillingGrid F b d count H) (interpolationMatrix H) count (succ H) (succ H))
      count (succ H) := by
  have hs := h.shift.shift
  unfold coefficientAgreement TerminalWeylCoefficientSplit.equalRow
  refine .allI (.impI (.allI (.impI ?_)))
  simp [Fm.shift, Syn.shift] at hs ⊢
  exact (coefficients_from_grid_at _ _ _ _ _ _ (var 0) Prf.hyp1 (Order.le_of_lt_succ Prf.hyp0)
      (bound_at _ _ _ _ _ _ hs.wk.wk Prf.hyp1)).eqTrans
    (recode_eq _ (GaussianRationalHorner.canonical_congr (right_map_cell _ _ _ _ _ _ (var 0) Prf.hyp1 Prf.hyp0)
      (GaussianRationalFiniteSum.sum_canonical _ _ _))).eqSymm

/-- The reverse action on the literal values at the common grid. -/
def gridExpansion (S F B b d r s : PTm n) : Fm PTm n :=
  let H := commonHorizon F B b d r s
  let L := succ H
  coefficientAgreement (rightMap S (fillingGrid F b d r H) s r L) (fillingGrid B b d s H) s L

/-- Interpolation sends the given scalar grid expansion to the original coefficient identity. -/
theorem coefficient_reverse_of_grid (S F B b d r s : PTm n)
    (h : Γ ⊢[PRAAx] gridExpansion S F B b d r s) :
    Γ ⊢[PRAAx]
      let H := commonHorizon F B b d r s
      let L := succ H
      coefficientAgreement (rightMap S (coefficientTable F b d r H) s r L)
        (coefficientTable B b d s H) s L := by
  let H := commonHorizon F B b d r s
  let L := succ H
  let M := coefficientTable F b d r H
  let Basis := coefficientTable B b d s H
  let V := fillingGrid F b d r H
  let U := fillingGrid B b d s H
  let W := interpolationMatrix H
  have m : Γ ⊢[PRAAx] coefficientAgreement M (rightMap V W r L L) r L :=
    reconstructed_table F b d r H (common_bound_left F B b d r s)
  have basis : Γ ⊢[PRAAx] coefficientAgreement Basis (rightMap U W s L L) s L :=
    reconstructed_table B b d s H (common_bound_right F B b d r s)
  have cellEq {k : ℕ} {Δ : List (Fm PTm k)} (S M Basis V U W r s L i e : PTm k)
      (hM : Δ ⊢[PRAAx] coefficientAgreement M (rightMap V W r L L) r L)
      (hB : Δ ⊢[PRAAx] coefficientAgreement Basis (rightMap U W s L L) s L)
      (hGrid : Δ ⊢[PRAAx] coefficientAgreement (rightMap S V s r L) U s L)
      (hi : Δ ⊢[PRAAx] lt i s) (he : Δ ⊢[PRAAx] lt e L) :
      Δ ⊢[PRAAx] recode (cell (rightMap S M s r L) i e) ≐ recode (cell Basis i e) := by
    let Y := rightMap V W r L L
    let Z := rightMap S V s r L
    have step := (right_map_cell S M s r L i e hi he).eqTrans
      ((right_dot_agreement S M Y r L i e hM he).eqTrans
        ((right_map_cell S Y s r L i e hi he).eqSymm.eqTrans
          ((right_map_assoc_at S V W s r L L i e hi he).eqSymm.eqTrans
            ((right_map_cell Z W s L L i e hi he).eqTrans
              ((dot_agreement Z U W s L i e hGrid hi).eqTrans (right_map_cell U W s L L i e hi he).eqSymm)))))
    exact (recode_congr step).eqTrans (agreement_at Basis (rightMap U W s L L) s L i e hB hi he).eqSymm
  have hgrid : Γ ⊢[PRAAx] coefficientAgreement (rightMap S V s r L) U s L := h
  have hm := m.shift.shift; have hb := basis.shift.shift; have hg := hgrid.shift.shift
  change Γ ⊢[PRAAx] coefficientAgreement (rightMap S M s r L) Basis s L
  unfold coefficientAgreement TerminalWeylCoefficientSplit.equalRow
  refine .allI (.impI (.allI (.impI ?_)))
  simp only [Fm.shift, Syn.shift, subst_coefficientAgreement, subst_rightMap, subst_lt,
    Syn.subst_var, List.map_cons, List.map_map] at hm hb hg ⊢
  exact cellEq _ _ _ _ _ _ _ _ _ _ (var 0) hm.wk.wk hb.wk.wk hg.wk.wk Prf.hyp1 Prf.hyp0

/-- The source identity-minor action suffices on a finite grid to prove the actual marked value rank. -/
theorem value_rank_of_grid_expansion_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 11
    (let H := commonHorizon (var 4) (var 5) (var 6) (var 3) (var 7) (var 8)
     let L := succ H
     let Basis := coefficientTable (var 5) (var 6) (var 3) (var 8) H
     let M := coefficientTable (var 4) (var 6) (var 3) (var 7) H
     rank (transpose Basis (var 8) L) L (var 8) ≐ var 8 ⟶
      gridExpansion (splitting (var 0) (var 1) (var 2) (var 3) (var 8) (var 7))
        (var 4) (var 5) (var 6) (var 3) (var 7) (var 8) ⟶
      shape (var 9) (var 8) (var 10) ⟶
      rank (valueRows (fillingCoordinates M Basis (var 7) (var 8) L)
        (var 9) (var 7) (var 8) (var 10)) (var 7) (var 10) ≐ rank (var 9) (var 8) (var 10)) :=
  closeUniv 11 (.impI (.impI (.impI (value_rows_rank _ _ _ _ _ _ Prf.hyp0
    (coefficient_split _ _ _ _ _ _ Prf.hyp1.wk (coefficient_reverse_of_grid _ _ _ _ _ _ _ Prf.hyp1))))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingGridReverse
