import IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.GaussianReplacedRows
import IPRADerivations.Analysis.LinearAlgebra.Determinants.SpecialMatrices.GaussianIdentityRowReplacement
import IPRADerivations.Analysis.LinearAlgebra.Determinants.SpecialMatrices.GaussianScalarTriangularDeterminant

/-! # Leading minors of a lower block unitriangular matrix

Allow arbitrary data below the first h rows in the first h columns.
Every leading principal minor is one. Replacing one of the first h
rows reads an individual entry of the data block. -/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.GaussianCornerMinors

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianIdentityRowReplacement (identityRow exceptRow determinant)
open GaussianInitialSelectors (initialRows subst_initialRows initial_at initial_in
  replacedRows subst_replacedRows replaced_in replaced_at replaced_other)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (delta subst_delta)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalSyntheticDivision (qone qone_canonical qzero_canonical)
open GaussianScalarColumnSelection (cell_congr)
open GaussianScalarDeterminant (scalarDet)
open GaussianScalarTriangularDeterminant (unit_triangular_det aboveZeros aboveRow diagonalOnes)
open GaussianTranslatedNonconstant (recode subst_recode recode_congr recode_eq recode_canonical)
open TerminalFillingMinorAction (minorTable subst_minorTable minor_at selection_in_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A m h k i j r s : PTm n}

def fixedRow (A m h i : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶
    (lt (Syn.shift i) (Syn.shift h) ⋎ le (Syn.shift h) (var 0)) ⟶
    recode (cell (Syn.shift A) (Syn.shift i) (var 0)) ≐ delta (Syn.shift i) (var 0))

def corner (A m h : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ fixedRow (Syn.shift A) (Syn.shift m) (Syn.shift h) (var 0))

ipra_subst fixedRow [subst_recode,subst_cell,subst_delta]
ipra_subst corner [subst_fixedRow]

theorem outside (c : Γ ⊢[PRAAx] corner A m h) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j m) (p : Γ ⊢[PRAAx] lt i h ⋎ le h j) :
    Γ ⊢[PRAAx] recode (cell A i j) ≐ delta i j := by
  ipra_elim c at i with [hi] using [corner,subst_fixedRow]
    at j with [hj,p] using [fixedRow,subst_recode,subst_cell,subst_delta]

private theorem principal_at (c : Γ ⊢[PRAAx] corner A m h) (fit : Γ ⊢[PRAAx] le k m)
    (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k) (p : Γ ⊢[PRAAx] le i j) :
    Γ ⊢[PRAAx] cell (minorTable A (initialRows k) (initialRows k) m k) i j ≐ delta i j := by
  have pos : Γ ⊢[PRAAx] lt i h ⋎ le h j := by
    ipra_cases lt_or_le i h as [top,bot] with [p]
    · exact .orI₁ top
    · exact .orI₂ (le_trans bot p)
  exact (minor_at _ _ _ _ _ _ _ hi hj (selection_in_at (initial_in _ _ fit) hi)).eqTrans
    ((recode_congr (cell_congr (.eqRefl A) (initial_at _ _ hi) (initial_at _ _ hj))).eqTrans
      (outside c (lt_of_lt_of_le hi fit) (lt_of_lt_of_le hj fit) pos))

theorem principal (c : Γ ⊢[PRAAx] corner A m h) (fit : Γ ⊢[PRAAx] le k m) :
    Γ ⊢[PRAAx] scalarDet (minorTable A (initialRows k) (initialRows k) m k) k ≐ qone := by
  refine unit_triangular_det _ _ (.orI₂ ?_) ?_
  · unfold aboveZeros aboveRow
    ipra_enter [hi,hj,up] with [c,fit] using [subst_corner,subst_minorTable,subst_initialRows,subst_recode,subst_cell]
    exact (recode_congr ((principal_at c fit hi hj (le_of_lt up)).eqTrans
      (delta_unequal _ _ (Common.ne_of_lt up)))).eqTrans (recode_eq _ qzero_canonical)
  · unfold diagonalOnes
    ipra_enter [hi] with [c,fit] using [subst_corner,subst_minorTable,subst_initialRows,subst_recode,subst_cell]
    exact (recode_congr ((principal_at c fit hi hi (le_refl _)).eqTrans
      (delta_equal _ _ (.eqRefl _)))).eqTrans (recode_eq _ qone_canonical)

theorem replacement (c : Γ ⊢[PRAAx] corner A m h) (fit : Γ ⊢[PRAAx] le h m)
    (hs : Γ ⊢[PRAAx] lt s h) (hr : Γ ⊢[PRAAx] lt r m) :
    Γ ⊢[PRAAx] scalarDet (minorTable A (replacedRows h s r) (initialRows h) m h) h ≐
      recode (cell A r s) := by
  have valid := replaced_in h s r m fit hs hr
  refine (determinant hs ?_).eqTrans ?_
  · unfold exceptRow identityRow
    ipra_enter [hi,ne,hj] with [c,fit,valid] using [subst_corner,subst_minorTable,
      subst_initialRows,subst_replacedRows,subst_recode,subst_cell,subst_delta,TerminalFillingMinorAction.subst_selectionIn]
    refine (recode_congr (minor_at _ _ _ _ _ _ _ hi hj (selection_in_at valid hi))).eqTrans
      ((recode_eq _ (recode_canonical _)).eqTrans ?_)
    exact (recode_congr (cell_congr (.eqRefl _) (replaced_other _ _ _ _ hi ne)
      (initial_at _ _ hj))).eqTrans (outside c (lt_of_lt_of_le hi fit) (lt_of_lt_of_le hj fit) (.orI₁ hi))
  · have a := minor_at A _ (initialRows h) _ _ _ _ hs hs (selection_in_at valid hs)
    exact (recode_congr a).eqTrans ((recode_eq _ (recode_canonical _)).eqTrans
      (recode_congr (cell_congr (.eqRefl _) (replaced_at _ _ _ hs) (initial_at _ _ hs))))

#print axioms subst_fixedRow
#print axioms subst_corner
#print axioms outside
#print axioms principal
#print axioms replacement

end LeanProofs.IPRA.Analysis.GaussianCornerMinors
