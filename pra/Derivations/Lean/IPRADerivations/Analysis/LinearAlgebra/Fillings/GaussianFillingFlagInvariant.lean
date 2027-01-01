import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingFlagProjection
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingPowerCurve
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianPowerColumnSpan

/-! # Stability of the flag coefficient span

For any scalar, the column of its consecutive powers gives a sample
at the corresponding Kronecker powers. A grouped action carries it
to a new sample and the flag projection fixes that sample. Recover
the same equality on all coefficients by univariate interpolation. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianPowerColumn (powerColumn subst_powerColumn fixesPowers fixes_product)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open SpreadMassFibers (covers subst_covers)
open SpreadMatrixTrace (same row subst_same chain pre flip)
open TerminalDiagramRadix (diagramRadix subst_diagramRadix)
open TerminalFillingProductAction (retainedFillingCount subst_retainedFillingCount
  fillingValid subst_fillingValid)
open TerminalNullFrame.MinorSubst (powerVector subst_powerVector)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D d E M y : PTm n} {g : PTm 2}

theorem flag_power (z : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (h : Γ ⊢[PRAAx] labelBounds D d M) :
    let m := retainedFillingCount D d
    let r := succ (flagDegree D d)
    Γ ⊢[PRAAx] same (rightMap (flagTable D d) (powerColumn z r) m r one)
      (samples D (powerVector (diagramRadix D d) z M) d) m one := by
  dsimp only [same,row]
  ipra_enter [hi,hj] with [hd,h] using [subst_fillingValid,subst_labelBounds,subst_cell,subst_samples,
    subst_powerVector,subst_powerColumn,subst_rightMap,subst_retainedFillingCount,subst_diagramRadix,
    subst_flagTable,subst_flagDegree]
  ipra_rw [Order.eq_zero_of_lt_one hj] using [subst_cell]
  exact (right_map_cell _ _ _ _ _ _ _ hi (le_refl one)).eqTrans
    (flag_power_value _ hd hi (retained_range hd h hi))

theorem labelled_power (z : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y) :
    let L := labelled g D E d M y
    let r := retainedFillingCount L d
    let W := succ (flagDegree L d)
    let w := powerVector (diagramRadix L d) z (coordinateCount E M)
    Γ ⊢[PRAAx] same (rightMap (flagTable L d) (powerColumn z W) r W one)
      (samples L w d) r one :=
  flag_power z (labelled_valid g E M y hd) (labelled_bounds c h)

theorem fixed_power_action (A z : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y) :
    let L := labelled g D E d M y
    let r := retainedFillingCount L d
    let W := succ (flagDegree L d)
    let U := operator L (byGroup g A d y) d
    let v := rightMap U (rightMap (flagTable L d) (powerColumn z W) r W one) r r one
    Γ ⊢[PRAAx] same (rightMap (flagProjection L d) v r r one) v r one := by
  intro L r W U v
  have e := chain (pre U r (labelled_power z hd c h)) (labelled_action A _ hd c h)
  exact chain (pre _ _ e) (chain (labelled_fixed _ hd c h) (flip e))

theorem flag_invariant (A : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y) :
    let L := labelled g D E d M y
    let r := retainedFillingCount L d
    let W := succ (flagDegree L d)
    let U := operator L (byGroup g A d y) d
    let V := rightMap U (flagTable L d) r r W
    Γ ⊢[PRAAx] same (rightMap (flagProjection L d) V r r W) V r W := by
  dsimp only
  apply fixes_product
  unfold fixesPowers
  refine .allI ?_
  have hd' := hd.shift
  have c' := c.shift
  have h' := h.shift
  simp only [Fm.shift,Syn.shift,subst_covers,subst_assignedDimensions,subst_fillingValid,
    subst_labelled,subst_operator,subst_byGroup,subst_retainedFillingCount,subst_flagTable,
    subst_flagProjection,subst_flagDegree,PTm.subst_succ] at hd' c' h' ⊢
  exact fixed_power_action _ (var 0) hd' c' h'

#print axioms flag_power
#print axioms labelled_power
#print axioms fixed_power_action
#print axioms flag_invariant

end LeanProofs.IPRA.Analysis.GaussianFillingAction
