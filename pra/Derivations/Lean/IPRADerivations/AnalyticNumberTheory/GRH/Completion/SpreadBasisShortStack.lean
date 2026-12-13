import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisShortBlock

/-! Filling the selected class commutes with inserting the empty
classes. In particular it produces a genuine column of the block
diagonal expansion, with no rescaling. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.Short

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qzero subst_qzero)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at subst_scalarData sum_zero_of_terms)
open GaussianRationalRightMapRank (rightMap right_map_cell)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_right)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open GaussianScalarColumnSelection (cell_congr)
open GaussianTranslatedNonconstant (recode subst_recode)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open SpreadNeighborRepeatedColumns (copies subst_copies offset_lt hit miss)
open TerminalReferenceGram (coordinates coordinate_at subst_coordinates)
open TerminalSourceShortNorm (stackedRows stacked_row_at)
open SpreadOrthogonalProjector (gram adjoint adjoint_at subst_adjoint)
open GaussianRationalConjugation (point_congr)
open TerminalSourceShortNorm (subst_stackedRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (F X C c b k v s j l : PTm n)
variable (h : Γ ⊢[PRAAx] corresponds X C c k v s j l)
variable (hj : Γ ⊢[PRAAx] lt j v) (hl : Γ ⊢[PRAAx] lt l (s*c))
include h hj hl

theorem stacked_at (p t : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hp : Γ ⊢[PRAAx] lt p c) (ht : Γ ⊢[PRAAx] lt t b) :
    Γ ⊢[PRAAx] cell (stackedRows F X c b k v) (b*p+t) j ≐
      cell (copies (rightMap F C b k s) b s c) (b*p+t) l := by
  refine (stacked_row_at _ _ _ _ _ _ _ _ _ hb hp ht hj).eqTrans
    ((right_map_cell F (entry X p) b k v t j ht hj).eqTrans ?_)
  ipra_cases (eq_or_ne p (quo l s)) as [same,different] with [h,hj,hl,hp,ht]
  · have low : _ ⊢[PRAAx] lt (rem l s) s :=
      (div_mod_at (Common.pos_of_one_le (OrderTactics.one_le_of_mul_left
        (le_trans (Common.one_le_succ _) hl)))).andE₂
    exact (active_dot F t h hj hl hp same).eqTrans
      ((right_map_cell _ _ _ _ _ _ _ ht low).eqSymm.eqTrans (hit _ ht hp hl same).eqSymm)
  · exact (other_dot F t h hj hl hp different).eqTrans (miss _ ht hp hl different).eqSymm

theorem stacked (t : PTm n) (ht : Γ ⊢[PRAAx] lt t (b*c)) :
    Γ ⊢[PRAAx] cell (stackedRows F X c b k v) t j ≐
      cell (copies (rightMap F C b k s) b s c) t l := by
  have hb := OrderTactics.one_le_of_mul_left (le_trans (Common.one_le_succ _) ht)
  have qr := div_mod_at (x := t) (Common.pos_of_one_le hb)
  have hp := Division.quo_lt_of_lt_mul (Common.pos_of_one_le hb) ht
  exact (cell_congr (.eqRefl _) qr.andE₁ (.eqRefl _)).eqTrans
    ((stacked_at F X C c b k v s j l h hj hl _ _ hb hp qr.andE₂).eqTrans
      (cell_congr (.eqRefl _) qr.andE₁.eqSymm (.eqRefl _)))

#print axioms stacked_at
#print axioms stacked

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.Short
