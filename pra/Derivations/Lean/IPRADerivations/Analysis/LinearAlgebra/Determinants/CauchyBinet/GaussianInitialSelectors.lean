import IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.GaussianInitialMinor

/-! # Prefix selectors for a rectangular minor

A selector agreeing with the initial segment can be replaced by
the identity word in a minor. Selecting rows before a matrix product
gives the same dot sums as reading the selected output rows. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianInitialSelectors

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (identity_lookup)
open TerminalRowMinor (rowSelectionTable subst_rowSelectionTable row_selection_at)
open TerminalFillingMinorAction (selectionIn selection_in_at subst_selectionIn minorTable minor_at subst_minorTable)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at subst_scalarData)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_left)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianScalarDeterminant (scalarDet scalarCellsEqual scalarRowEqual scalar_det_congr)
open GaussianRationalValueEquality (value_equal_of_code)
open GaussianTranslatedNonconstant (recode_congr)
open GaussianInitialMinor (initialColumns subst_initialColumns)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def initialRows (h : PTm n) := Foundations.RuntimePermutationWords.identity h
ipra_subst initialRows

theorem initial_at (h i : PTm n) (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] entry (initialRows h) i ≐ i := identity_lookup h i hi

theorem initial_in (h m : PTm n) (hm : Γ ⊢[PRAAx] le h m) :
    Γ ⊢[PRAAx] selectionIn (initialRows h) h m := by
  unfold selectionIn
  ipra_enter [hi] with [hm] using [subst_initialRows]
  exact lt_congr (initial_at _ _ hi).eqSymm (.eqRefl _) (lt_of_lt_of_le hi hm)

theorem selected_dot (A B P h m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] scalarDot (rowSelectionTable A P h m) B m i j ≐
      scalarDot A B m (entry P i) j := by
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [ha] with [hi] using [subst_scalarData,subst_rowSelectionTable,subst_entry]
  refine (scalar_body_at _ _ _ _ _).eqTrans ?_
  exact (qmul_congr (row_selection_at _ _ hi ha) (.eqRefl _)).eqTrans
    ((qmul_recode_left _ _).eqTrans (scalar_body_at _ _ _ _ _).eqSymm)

theorem selector_det (A I P m h : PTm n) (hi : Γ ⊢[PRAAx] selectionIn I h m)
    (hp : Γ ⊢[PRAAx] initialColumns P h) :
    Γ ⊢[PRAAx] scalarDet (minorTable A I P m h) h ≐
      scalarDet (minorTable A I (initialRows h) m h) h := by
  apply scalar_det_congr
  unfold scalarCellsEqual scalarRowEqual
  ipra_enter [ha,hk] with [hi,hp] using [subst_selectionIn,subst_initialColumns,subst_minorTable,
    subst_initialRows]
  have row := selection_in_at hi ha
  have col := (GaussianInitialMinor.initial_at _ _ _ hp hk).eqTrans (initial_at _ _ hk).eqSymm
  exact value_equal_of_code ((minor_at _ _ _ _ _ _ _ ha hk row).eqTrans
    ((recode_congr (entry_congr (.eqRefl _) col)).eqTrans (minor_at _ _ _ _ _ _ _ ha hk row).eqSymm))

theorem prefix_columns (h : PTm n) :
    Γ ⊢[PRAAx] initialColumns (initialRows h) h := by
  unfold initialColumns
  ipra_enter [hk] using [subst_initialRows]
  exact initial_at _ _ hk

#print axioms initial_at
#print axioms initial_in
#print axioms selected_dot
#print axioms selector_det
#print axioms prefix_columns

end LeanProofs.IPRA.Analysis.GaussianInitialSelectors
