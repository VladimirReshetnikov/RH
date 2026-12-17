import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingRecords
import IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalFillingMinorCongruence

/-! Matrix multiplication in each column of a diagram. The two
index lists are independent, and no common dimension is required. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

open TerminalFillingProductAction (fillingProduct subst_columnProductMinor)
open private productMinorBody columnProductMinor column_product_read from
  IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalFillingProductAction

def factor (D A P Q k : PTm n) :=
  let c := entry D k
  scalarDet (minorTable (entry A k) (entry P k) (entry Q k) (dimension c) (height c)) (height c)

ipra_subst factor

private def factors : PTm 2 :=
  let x := fstT (var 1)
  let y := sndT (var 1)
  factor (fstT x) (sndT x) (fstT y) (sndT y) (var 0)

/-- A product of selected minors, one for each of the first d columns. -/
def value (D A P Q d : PTm n) :=
  qprod factors d (pairT (pairT D A) (pairT P Q))

ipra_subst value

theorem factor_at (D A P Q k : PTm n) :
    Γ ⊢[PRAAx] inst2 factors k (pairT (pairT D A) (pairT P Q)) ≐ factor D A P Q k := by
  ipra_eval [factors,subst_factor]

def composeAt (D A B k : PTm n) :=
  let b := dimension (entry D k)
  rightMap (entry A k) (entry B k) b b b

ipra_subst composeAt

private def composeBody : PTm 2 :=
  let x := sndT (var 1)
  composeAt (fstT (var 1)) (fstT x) (sndT x) (var 0)

/-- Compose two sequences of square matrices pointwise. -/
def composition (D A B d : PTm n) :=
  sequence composeBody d (pairT D (pairT A B))

ipra_subst composition

theorem composition_at (D A B : PTm n) {d k : PTm n} (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] entry (composition D A B d) k ≐ composeAt D A B k := by
  refine (sequence_decode composeBody (x := pairT D (pairT A B)) hk).eqTrans ?_
  ipra_eval [composeBody,subst_composeAt]

private theorem compiled_factor (D A B P Q : PTm n) {d k : PTm n} (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] inst2 productMinorBody k (records D A B P Q d) ≐
      factor D (composition D A B d) P Q k := by
  simp only [inst2,productMinorBody,subst_columnProductMinor,subst_entry,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have e : Γ ⊢[PRAAx] columnProductMinor (entry (records D A B P Q d) k) ≐
      columnProductMinor (pack D A B P Q k) := by
    ipra_congr (columnProductMinor (var 0) : PTm 1) with [record_at D A B P Q hk]
      using [subst_columnProductMinor]
  refine e.eqTrans ((column_product_read _ _ _ _ _ _).eqTrans ?_)
  exact minor_congr (composition_at D A B hk).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) (.eqRefl _)

theorem value_composition (D A B P Q d : PTm n) :
    Γ ⊢[PRAAx] value D (composition D A B d) P Q d ≐ fillingProduct (records D A B P Q d) d := by
  refine product_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hk] using [subst_composition,subst_records]
  exact (factor_at _ _ _ _ _).eqTrans (compiled_factor _ _ _ _ _ hk).eqSymm

#print axioms value_composition

end LeanProofs.IPRA.Analysis.GaussianFillingAction
