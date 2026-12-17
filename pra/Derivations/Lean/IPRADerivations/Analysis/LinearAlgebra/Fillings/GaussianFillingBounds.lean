import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingMatrix
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingHeights
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantBound
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianIntegerParts

/-!
# Gaussian entry bounds for a filling action

A column of height h contributes at most (M J)^h when the entries
have norm at most J and the height is at most M. Multiplying the
column bounds adds their heights, without introducing a factor for
the number of fillings. For the square action it suffices to bound
the ambient dimensions, since the row lists are increasing.
-/

set_option autoImplicit false
set_option maxHeartbeats 570000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (bound_congr qone_bounded bounded_product_one)
open GaussianCharacteristicFactorBounds (entryBounds rowBounds subst_entryBounds entry_bound_at)
open GaussianRationalFiniteProduct (product_zero product_succ)
open GaussianScalarDeterminant (determinant_bound)
open TerminalFillingProductAction (dimension subst_dimension height
  fillingValid subst_fillingValid retainedFillingCount subst_retainedFillingCount)
open TerminalFillingDiagramRows (diagramRowValid subst_diagramRowValid diagram_row_at decoded_valid)
open TerminalFillingMinorAction (minorTable subst_minorTable selectionIn subst_selectionIn
  selection_in_at minor_at)
open SpreadColumnBasis.Short (heights subst_heights bounded_recode)
open private factors from IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingMinors

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Per-column bounds on the original matrices, in their own dimensions. -/
def entriesBounded (D A d J : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift d) ⟶ entryBounds (entry (Syn.shift A) (var 0))
    (dimension (entry (Syn.shift D) (var 0))) (Syn.shift J))

ipra_subst entriesBounded [Syn.shift_subst,Syn.subst_shift,subst_entryBounds,subst_dimension,subst_entry]

theorem entries_at {D A d J k : PTm n} (h : Γ ⊢[PRAAx] entriesBounded D A d J)
    (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] entryBounds (entry A k) (dimension (entry D k)) J := by
  ipra_elim h at k with [hk] using [entriesBounded,subst_entryBounds,subst_dimension,subst_entry]

theorem minor_entry_bounds (A P Q b m J : PTm n)
    (hp : Γ ⊢[PRAAx] selectionIn P m b) (hq : Γ ⊢[PRAAx] selectionIn Q m b)
    (h : Γ ⊢[PRAAx] entryBounds A b J) :
    Γ ⊢[PRAAx] entryBounds (minorTable A P Q b m) m J := by
  unfold entryBounds rowBounds
  ipra_enter [hi,hj] with [hp,hq,h] using [subst_selectionIn,subst_minorTable,subst_entryBounds,subst_cell]
  have pi := selection_in_at hp hi
  have qj := selection_in_at hq hj
  exact bound_congr (minor_at _ _ _ _ _ _ _ hi hj pi).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_recode _ _ _ (le_refl _) (entry_bound_at _ _ _ _ _ h pi qj))

theorem factor_bound {D A P Q d M J k : PTm n}
    (hp : Γ ⊢[PRAAx] diagramRowValid D P d) (hq : Γ ⊢[PRAAx] diagramRowValid D Q d)
    (hm : Γ ⊢[PRAAx] heights D d M) (h : Γ ⊢[PRAAx] entriesBounded D A d J)
    (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] bounded (factor D A P Q k) (pw (M * J) (height (entry D k))) one :=
  determinant_bound _ _ _ _ (height_le hm hk)
    (minor_entry_bounds _ _ _ _ _ _ (diagram_row_at _ _ _ _ hp hk)
      (diagram_row_at _ _ _ _ hq hk) (entries_at h hk))

private def prefixBound (D A P Q C k : PTm n) :=
  bounded (value D A P Q k) (pw C (heightSum D k)) one
ipra_subst prefixBound

private theorem bound_step {D A P Q C k : PTm n}
    (prev : Γ ⊢[PRAAx] prefixBound D A P Q C k)
    (hk : Γ ⊢[PRAAx] bounded (factor D A P Q k) (pw C (height (entry D k))) one) :
    Γ ⊢[PRAAx] prefixBound D A P Q C (succ k) := by
  have next := (product_succ (Γ := Γ) factors k (pairT (pairT D A) (pairT P Q))).eqTrans
    (GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _) (factor_at _ _ _ _ _))
  have radius := (congrAp2 (Γ := Γ) powF (height_sum_succ D k) (.eqRefl C)).eqTrans (pw_add _ _ _)
  exact bound_congr next.eqSymm radius.eqSymm (.eqRefl _) (bounded_product_one prev hk)

theorem value_bound (D A P Q d M J : PTm n)
    (hp : Γ ⊢[PRAAx] diagramRowValid D P d) (hq : Γ ⊢[PRAAx] diagramRowValid D Q d)
    (hm : Γ ⊢[PRAAx] heights D d M) (h : Γ ⊢[PRAAx] entriesBounded D A d J) :
    Γ ⊢[PRAAx] bounded (value D A P Q d) (pw (M * J) (heightSum D d)) one := by
  change Γ ⊢[PRAAx] prefixBound D A P Q (M * J) d
  ipra_qfind_upto d with (prefixBound (Syn.shift D) (Syn.shift A) (Syn.shift P)
    (Syn.shift Q) (Syn.shift (M * J)) (var 0)) (le_QF _ _) [subst_prefixBound]
  · refine bound_congr (product_zero _ _).eqSymm ?_ (.eqRefl _) qone_bounded
    exact ((congrAp2 powF (height_sum_zero D) (.eqRefl _)).eqTrans (pw_zero _)).eqSymm
  · ipra_step [prev,hk] with [hp,hq,hm,h] using
      [subst_prefixBound,subst_diagramRowValid,subst_heights,subst_entriesBounded]
    exact bound_step prev (factor_bound hp hq hm h hk)

theorem operator_bound_of_heights (D A d M J : PTm n) {i j : PTm n}
    (hd : Γ ⊢[PRAAx] fillingValid D d) (hm : Γ ⊢[PRAAx] heights D d M)
    (h : Γ ⊢[PRAAx] entriesBounded D A d J)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d))
    (hj : Γ ⊢[PRAAx] lt j (retainedFillingCount D d)) :
    Γ ⊢[PRAAx] bounded (cell (operator D A d) i j) (pw (M * J) (heightSum D d)) one :=
  bound_congr (operator_at D A d hi hj).eqSymm (.eqRefl _) (.eqRefl _)
    (value_bound _ _ _ _ _ _ _ (decoded_valid _ _ _ hd) (decoded_valid _ _ _ hd) hm h)

theorem operator_bound (D A d M J : PTm n) {i j : PTm n}
    (hd : Γ ⊢[PRAAx] fillingValid D d) (hm : Γ ⊢[PRAAx] dimensions D d M)
    (h : Γ ⊢[PRAAx] entriesBounded D A d J)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d))
    (hj : Γ ⊢[PRAAx] lt j (retainedFillingCount D d)) :
    Γ ⊢[PRAAx] bounded (cell (operator D A d) i j) (pw (M * J) (heightSum D d)) one :=
  operator_bound_of_heights D A d M J hd (heights_of_dimensions hd hm hi) h hi hj

theorem operator_entry_bounds (D A d M J : PTm n)
    (hd : Γ ⊢[PRAAx] fillingValid D d) (hm : Γ ⊢[PRAAx] dimensions D d M)
    (h : Γ ⊢[PRAAx] entriesBounded D A d J) :
    Γ ⊢[PRAAx] entryBounds (operator D A d) (retainedFillingCount D d) (pw (M * J) (heightSum D d)) := by
  unfold entryBounds rowBounds
  ipra_enter [hi,hj] with [hd,hm,h] using [subst_fillingValid,subst_dimensions,subst_entriesBounded,
    subst_operator,subst_retainedFillingCount,subst_heightSum,subst_cell]
  exact operator_bound _ _ _ _ _ hd hm h hi hj

#print axioms value_bound
#print axioms operator_bound
#print axioms operator_entry_bounds

end LeanProofs.IPRA.Analysis.GaussianFillingAction
