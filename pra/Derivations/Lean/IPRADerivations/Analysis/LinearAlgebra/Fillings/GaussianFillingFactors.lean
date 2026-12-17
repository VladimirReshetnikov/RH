import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingMinors
import IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalFillingCompactDot
import IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalFillingDiagramFactors

/-! Both sides of the compact expansion use exactly the same
intermediate filling, independent of the matrices and selections. -/

set_option autoImplicit false
set_option maxHeartbeats 760000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open GaussianRationalMatrixFiniteSums (scalarData scalarFields subst_scalarFields scalar_fields_at)
open TerminalFillingProductAction (columnData subst_columnData dimension height subst_dimension subst_height
  sameColumnShape fillingValid columnValid selection_transport retainedFillingCount subst_retainedFillingCount)
open TerminalFillingDiagramRows (diagramRowValid subst_diagramRowValid diagram_row_at
  decodedFilling subst_decodedFilling decoded_valid)

open GaussianRationalFiniteProduct (qprod subst_qprod product_congr_bounded)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open TerminalFillingMinorAction (minorTable subst_minorTable)
open TerminalNullFrame.MinorSubst (minor_congr)

open TerminalFillingProductAction (retained_count_of_shape subst_fillingRadix subst_retainedFillingWord
  compactLeft compactRight compact_right_minor_at)
open TerminalNullFrame.MinorSubst (compact_left_minor_at)
open TerminalFillingDiagramFactors (decoded_column_of_shape)
open GaussianRationalTupleExpansion (subst_choiceData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (D A B P Q : PTm n) {d u : PTm n}

theorem count (d : PTm n) :
    Γ ⊢[PRAAx] retainedFillingCount (records D A B P Q d) d ≐ retainedFillingCount D d :=
  retained_count_of_shape _ _ _ (shape D A B P Q d)

theorem ordinal (hu : Γ ⊢[PRAAx] lt u (retainedFillingCount D d)) :
    Γ ⊢[PRAAx] lt u (retainedFillingCount (records D A B P Q d) d) :=
  lt_congr (.eqRefl _) (count D A B P Q d).eqSymm hu

theorem left_value (hu : Γ ⊢[PRAAx] lt u (retainedFillingCount D d)) :
    Γ ⊢[PRAAx] compactLeft (records D A B P Q d) d u ≐
      value D A P (decodedFilling D d u) d := by
  refine product_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hk] with [hu] using [subst_choiceData,subst_fillingRadix,subst_retainedFillingWord,
    subst_records,subst_decodedFilling,subst_retainedFillingCount]
  rw [← GaussianRationalTupleExpansion.choice_entry]
  ipra_scope k sh Δ shifting [D,A,B,P,Q,d]
  have h := ordinal D' A' B' P' Q' hu
  have s := shape_at D' A' B' P' Q' hk
  have r := decoded_column_of_shape _ _ _ _ _ (shape D' A' B' P' Q' d') h hk
  refine (compact_left_minor_at _ _ _ _ h hk).eqTrans (Prf.eqTrans ?_ (factor_at _ _ _ _ _).eqSymm)
  exact minor_congr (field_at D' A' B' P' Q' 0 hk) (field_at D' A' B' P' Q' 2 hk) r s.fstE s.sndE

theorem right_value (hu : Γ ⊢[PRAAx] lt u (retainedFillingCount D d)) :
    Γ ⊢[PRAAx] compactRight (records D A B P Q d) d u ≐
      value D B (decodedFilling D d u) Q d := by
  refine product_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hk] with [hu] using [subst_choiceData,subst_fillingRadix,subst_retainedFillingWord,
    subst_records,subst_decodedFilling,subst_retainedFillingCount]
  rw [← GaussianRationalTupleExpansion.choice_entry]
  ipra_scope k sh Δ shifting [D,A,B,P,Q,d]
  have h := ordinal D' A' B' P' Q' hu
  have s := shape_at D' A' B' P' Q' hk
  have r := decoded_column_of_shape _ _ _ _ _ (shape D' A' B' P' Q' d') h hk
  refine (compact_right_minor_at _ _ _ _ h hk).eqTrans (Prf.eqTrans ?_ (factor_at _ _ _ _ _).eqSymm)
  exact minor_congr (field_at D' A' B' P' Q' 1 hk) r (field_at D' A' B' P' Q' 3 hk) s.fstE s.sndE

#print axioms left_value
#print axioms right_value

end LeanProofs.IPRA.Analysis.GaussianFillingAction
