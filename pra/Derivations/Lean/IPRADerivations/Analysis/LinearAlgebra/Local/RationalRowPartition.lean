import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBlockMatrices
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics

/-! # Regrouping columns of a rational matrix

Horizontal concatenation preserves each cell under regrouping and
under insertion of an empty block on either side. -/

set_option autoImplicit false
set_option maxHeartbeats 510000

namespace LeanProofs.IPRA.Analysis.RationalRowPartition

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (subst_rationalEq)
open RationalBlockMatrices (hcatMat subst_hcatMat hcatMat_left hcatMat_right)
open RationalDivision (rationalEq_of_eq)
open RationalMatrixAlgebra (cell_congr matEq matEqRow)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem last_index {p q j : PTm n} (h : Γ ⊢[PRAAx] le (p+q) j) :
    Γ ⊢[PRAAx] monus (monus j p) q ≐ monus j (p+q) := by
  have split := (eq_add_of_le h).eqTrans (add_assoc _ _ _)
  have tail := (congrMonus split (.eqRefl p)).eqTrans (add_monus' _ p)
  exact (congrMonus tail (.eqRefl q)).eqTrans (add_monus' _ q)

theorem assoc_at (X Y Z : PTm n) {b p q r i j : PTm n}
    (hi : Γ ⊢[PRAAx] lt i b) (hj : Γ ⊢[PRAAx] lt j (p+q+r)) :
    Γ ⊢[PRAAx] cell (hcatMat (hcatMat X Y b p q) Z b (p+q) r) i j
      ≐ cell (hcatMat X (hcatMat Y Z b q r) b p (q+r)) i j := by
  ipra_rcases lt_or_le j p as first | later with [hi,hj]
  · have h := lt_of_lt_of_le first (le_add_right p q)
    exact (hcatMat_left _ _ _ _ _ _ _ hi h).eqTrans
      ((hcatMat_left _ _ _ _ _ _ _ hi first).eqTrans (hcatMat_left _ _ _ _ _ _ _ hi first).eqSymm)
  have e := eq_add_of_le later
  refine Prf.eqSymm ((hcatMat_right _ _ _ _ _ _ _ hi later (lt_congr (.eqRefl _) (add_assoc p q r) hj)).eqTrans ?_)
  ipra_rcases lt_or_le j (p+q) as mid | last with [hi,hj,later,e]
  · exact (hcatMat_left _ _ _ _ _ _ _ hi (by ipra_le! with [e,mid])).eqTrans
      ((hcatMat_left _ _ _ _ _ _ _ hi mid).eqTrans (hcatMat_right _ _ _ _ _ _ _ hi later mid)).eqSymm
  exact (hcatMat_right _ _ _ _ _ _ _ hi (by ipra_le! with [e,last]) (by ipra_le! with [e,hj])).eqTrans
    ((cell_congr (.eqRefl Z) (.eqRefl i) (last_index last)).eqTrans (hcatMat_right _ _ _ _ _ _ _ hi last hj).eqSymm)

theorem assoc (X Y Z b p q r : PTm n) :
    Γ ⊢[PRAAx] matEq (hcatMat (hcatMat X Y b p q) Z b (p+q) r)
      (hcatMat X (hcatMat Y Z b q r) b p (q+r)) b (p+q+r) := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] using [subst_cell,subst_rationalEq,subst_hcatMat]
  exact rationalEq_of_eq (assoc_at _ _ _ hi hj)

theorem empty_left (X Y b q : PTm n) :
    Γ ⊢[PRAAx] matEq (hcatMat X Y b zero q) Y b q := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] using [subst_cell,subst_rationalEq,subst_hcatMat]
  exact rationalEq_of_eq ((hcatMat_right _ _ _ _ _ _ _ hi (zero_le _)
    (lt_congr (.eqRefl _) (zero_add _).eqSymm hj)).eqTrans (cell_congr (.eqRefl _) (.eqRefl _) (monus_zero _)))

theorem empty_right (X Y b p : PTm n) :
    Γ ⊢[PRAAx] matEq (hcatMat X Y b p zero) X b p := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] using [subst_cell,subst_rationalEq,subst_hcatMat]
  exact rationalEq_of_eq (hcatMat_left _ _ _ _ _ _ _ hi hj)

#print axioms assoc
#print axioms empty_left
#print axioms empty_right

end LeanProofs.IPRA.Analysis.RationalRowPartition
