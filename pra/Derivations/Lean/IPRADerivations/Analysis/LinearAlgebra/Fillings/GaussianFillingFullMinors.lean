import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingNonzero
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingLabelPairing
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingPowerSpecialization
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingIdentityInputs
import IPRADerivations.Analysis.RationalArithmetic.Fibers.GaussianRationalCurveFibers
import IPRADerivations.Analysis.LinearAlgebra.Determinants.SpecialMatrices.GaussianScalarIdentityDeterminant

/-! # Simultaneous nonvanishing of the grouped determinants

Each group contributes its entire coordinate matrix as a single minor.
The identity matrices certify a nonzero polynomial. Its specializations
on the power curve detect invertibility in every group at once. -/

set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalCurveFibers (gaussian_one_nonzero)
open GaussianRationalHorner (evaluate qzero)
open GaussianRationalFiniteProduct (qprod product_congr_bounded)
open GaussianRationalProductAlgebra (product_one_of_terms product_zero_at)
open GaussianRationalPolynomialDegree (nonzeroCoefficients)
open GaussianRationalSyntheticDivision (qone)
open GaussianScalarColumnSelection (cell_congr)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open GaussianScalarIdentityDeterminant (identity_det_of_entries identityEntries identityRow)
open SourceCoefficientReductionPivotLayout (columnsLabelRange columnLabelRange columnLabelRangeAt)
open SpreadCodedMatrixAlgebra (matId_at)
open TerminalFillingProductAction (dimension subst_dimension)
open TerminalNullFrame.MinorSubst (powerVector power_specialization fillingValue evaluate_at
  columnValue subst_evaluation)
open TerminalFillingPolynomialProduct (fillingPolynomial fillingHorizon)
open TerminalFillingTraceLabelCounts (traceHeightSum)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E W M p b : PTm n}

private def fullBody : PTm 2 :=
  pairT (entry (fstT (var 1)) (var 0)) (dimension (entry (sndT (var 1)) (var 0)))

def fullMinors (E M : PTm n) :=
  sequence fullBody M (pairT (coordinateMatrices (var 0) E M zero) E)

private def determinantBody : PTm 2 :=
  scalarDet (entry (fstT (var 1)) (var 0)) (dimension (entry (sndT (var 1)) (var 0)))

def determinantProduct (E W M : PTm n) := qprod determinantBody M (pairT W E)

ipra_subst [fullMinors,determinantProduct]

theorem fullMinors_at (E : PTm n) (hp : Γ ⊢[PRAAx] lt p M) :
    Γ ⊢[PRAAx] entry (fullMinors E M) p ≐
      pairT (entry (coordinateMatrices (var 0) E M zero) p) (dimension (entry E p)) := by
  ipra_seq hp [fullBody,subst_entry,subst_dimension]

private theorem determinantBody_at (E W p : PTm n) :
    Γ ⊢[PRAAx] inst2 determinantBody p (pairT W E) ≐ scalarDet (entry W p) (dimension (entry E p)) := by
  ipra_eval [determinantBody,subst_scalarDet,subst_entry,subst_dimension]

theorem fullMinors_range (E M : PTm n) :
    Γ ⊢[PRAAx] columnsLabelRange (fullMinors E M) M (coordinateCount E M) := by
  unfold columnsLabelRange columnLabelRange columnLabelRangeAt
  ipra_enter [hp,hi,hj] using [subst_fullMinors,subst_coordinateCount,subst_entry]
  ipra_scope [i,j] sh _
  let E' := sh (Syn.shift E)
  let M' := sh (Syn.shift M)
  have e := fullMinors_at E' hp
  have u := lt_congr (.eqRefl _) e.sndE hi
  have v := lt_congr (.eqRefl _) e.sndE hj
  have read := read_coordinate (matrices_read (var 0) E' M' zero) hp u v
  simp only [inst2,Syn.subst_var,Matrix.cons_val_zero] at read
  exact lt_congr ((cell_congr e.fstE (.eqRefl i) (.eqRefl j)).eqTrans read).eqSymm
    (.eqRefl _) (coordinateIndex_lt hp u v)

theorem fullMinors_value (E M w : PTm n) :
    Γ ⊢[PRAAx] fillingValue w (fullMinors E M) M ≐ determinantProduct E (groupEvaluations E w M) M := by
  refine product_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hp] using [subst_fullMinors,subst_groupEvaluations]
  ipra_scope p sh Δ shifting [E,w]
  refine ipra_chain [evaluate_at _ _ _,?_,← determinantBody_at _ _ _]
  unfold columnValue
  have e := fullMinors_at E' hp
  ipra_rw [e.fstE,e.sndE,groupEvaluations_at E' w' hp] using [subst_evaluation,subst_scalarDet]

private theorem identity_factor (E : PTm n) (hp : Γ ⊢[PRAAx] lt p M) :
    let W := groupEvaluations E (labelValues E (identityInputs E M) M) M
    Γ ⊢[PRAAx] scalarDet (entry W p) (dimension (entry E p)) ≐ qone := by
  apply identity_det_of_entries
  unfold identityEntries identityRow
  ipra_enter [hi,hj] with [hp] using [subst_cell,subst_entry,subst_identityInputs,subst_labelValues,
    subst_groupEvaluations,subst_dimension]
  ipra_scope [i,j] sh _ shifting [E]
  exact ipra_chain [groupEvaluations_cell _ hp hi hj,labelValues_at _ hp hi hj,
    cell_congr (identityInputs_at E' hp) (.eqRefl i) (.eqRefl j),matId_at _ _ _ hi hj]

theorem fullMinors_identity (E M : PTm n) :
    Γ ⊢[PRAAx] fillingValue (labelValues E (identityInputs E M) M) (fullMinors E M) M ≐ qone := by
  refine (fullMinors_value _ _ _).eqTrans (product_one_of_terms _ _ _ ?_)
  ipra_enter [hp] using [subst_groupEvaluations,subst_labelValues,subst_identityInputs]
  exact (determinantBody_at _ _ _).eqTrans (identity_factor _ hp)

theorem fullMinors_nonzero (size : Γ ⊢[PRAAx] lt (traceHeightSum (fullMinors E M) M M) b) :
    let F := fullMinors E M
    Γ ⊢[PRAAx] nonzeroCoefficients (fillingPolynomial F b M) (fillingHorizon F b M) :=
  filling_nonzero_of_value (w := labelValues E (identityInputs E M) M) (fullMinors_range E M) size
    (.impI (gaussian_one_nonzero.impE ((fullMinors_identity E M).eqSymm.eqTrans Prf.hyp0)))

theorem fullMinors_power (E M b z : PTm n) :
    Γ ⊢[PRAAx] evaluate (fillingPolynomial (fullMinors E M) b M) z ≐
      determinantProduct E (groupEvaluations E (powerVector b z (coordinateCount E M)) M) M :=
  (power_specialization _ _ _ _ _ (fullMinors_range E M)).eqSymm.eqTrans (fullMinors_value _ _ _)

theorem determinantProduct_nonzero_at (nz : Γ ⊢[PRAAx] neg (determinantProduct E W M ≐ qzero))
    (hp : Γ ⊢[PRAAx] lt p M) :
    Γ ⊢[PRAAx] neg (scalarDet (entry W p) (dimension (entry E p)) ≐ qzero) :=
  .impI (nz.wk.impE (product_zero_at _ _ _ _ hp.wk ((determinantBody_at _ _ _).eqTrans Prf.hyp0)))

#print axioms subst_fullMinors
#print axioms subst_determinantProduct
#print axioms fullMinors_at
#print axioms determinantBody_at
#print axioms fullMinors_range
#print axioms fullMinors_value
#print axioms identity_factor
#print axioms fullMinors_identity
#print axioms fullMinors_nonzero
#print axioms fullMinors_power
#print axioms determinantProduct_nonzero_at

end LeanProofs.IPRA.Analysis.GaussianFillingAction
