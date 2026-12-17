import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingSamples
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingCongruence

/-! A simultaneous assignment on the labels realizes the matrix
action on all increasing fillings when it agrees with the individual
row combinations on the original label tables. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open TerminalFillingProductAction (fillingValid subst_fillingValid retainedFillingCount
  subst_retainedFillingCount compact_dot compactFactors compactLeft compactRight
  subst_compactLeft subst_compactRight)
open TerminalFillingDiagramRows (increasingFillings subst_increasingFillings increasing_filling_at
  diagramRowValid subst_diagramRowValid decodedFilling subst_decodedFilling decoded_valid)

open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence sequence_decode)
open TerminalFillingDiagramRows (diagramPolynomials subst_diagramPolynomials diagram_polynomial_at)
open TerminalNullFrame.MinorSubst (fillingValue subst_fillingValue)
open GaussianRationalMatrixFiniteSums (scalarDot subst_scalarDot)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open GaussianRationalMatrixFiniteSums (scalarFields subst_scalarFields)
open GaussianScalarDeterminant (scalarCellsEqual subst_scalarCellsEqual scalarRowEqual)
open GaussianRationalValueEquality (equal_values_of_recode_equal subst_valueEqual)
open GaussianTranslatedNonconstant (recode_congr)
open TerminalFillingProductAction (dimension subst_dimension)
open TerminalNullFrame.MinorSubst (evaluation_at)

theorem label_at (D w d k i j : PTm n) (hk : Γ ⊢[PRAAx] lt k d)
    (hi : Γ ⊢[PRAAx] lt i (dimension (entry D k))) (hj : Γ ⊢[PRAAx] lt j (dimension (entry D k))) :
    Γ ⊢[PRAAx] cell (entry (matrices D w d) k) i j ≐
      entry w (cell (scalarFields (fstT (entry D k)) 0) i j) := by
  ipra_rw [matrices_at D w d k hk]
  exact evaluation_at _ _ _ _ _ hi hj

def updatedRow (X Y E z b i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift b) ⟶
    entry (Syn.shift z) (cell (Syn.shift E) (Syn.shift i) (var 0)) ≐
      scalarDot (Syn.shift X) (Syn.shift Y) (Syn.shift b) (Syn.shift i) (var 0))

def updatedTable (X Y E z b : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift b) ⟶
    updatedRow (Syn.shift X) (Syn.shift Y) (Syn.shift E) (Syn.shift z) (Syn.shift b) (var 0))

def labelUpdate (D A w z d k : PTm n) :=
  updatedTable (entry A k) (entry (matrices D w d) k) (scalarFields (fstT (entry D k)) 0)
    z (dimension (entry D k))

ipra_subst updatedRow [Syn.shift_subst,Syn.subst_shift,subst_entry,subst_cell,subst_scalarDot]
ipra_subst updatedTable [Syn.shift_subst,Syn.subst_shift,subst_updatedRow]
ipra_subst labelUpdate [subst_updatedTable,subst_entry,subst_scalarFields,subst_dimension,subst_matrices]

theorem updated_at {X Y E z b i j : PTm n} (h : Γ ⊢[PRAAx] updatedTable X Y E z b)
    (hi : Γ ⊢[PRAAx] lt i b) (hj : Γ ⊢[PRAAx] lt j b) :
    Γ ⊢[PRAAx] entry z (cell E i j) ≐ scalarDot X Y b i j := by
  have r : Γ ⊢[PRAAx] updatedRow X Y E z b i := by
    ipra_elim h at i with [hi] using [updatedTable,subst_updatedRow]
  ipra_elim r at j with [hj] using [updatedRow,subst_entry,subst_cell,subst_scalarDot]

theorem label_update (D A w z d k : PTm n) (hk : Γ ⊢[PRAAx] lt k d)
    (h : Γ ⊢[PRAAx] labelUpdate D A w z d k) :
    Γ ⊢[PRAAx] scalarCellsEqual (entry (composition D A (matrices D w d) d) k)
      (entry (matrices D z d) k) (dimension (entry D k)) := by
  ipra_rw [composition_at D A (matrices D w d) hk]
  dsimp only [composeAt]
  unfold scalarCellsEqual scalarRowEqual
  ipra_enter [hi,hj] with [hk,h] using [subst_labelUpdate,subst_valueEqual,subst_cell,
    subst_rightMap,subst_entry,subst_matrices,subst_dimension]
  have e := updated_at h hi hj
  exact equal_values_of_recode_equal _ _ (recode_congr
    ((right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans (e.eqSymm.eqTrans (label_at _ _ _ _ _ _ hk hi hj).eqSymm)))

def updates (D A w z d : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift d) ⟶
    labelUpdate (Syn.shift D) (Syn.shift A) (Syn.shift w) (Syn.shift z) (Syn.shift d) (var 0))

ipra_subst updates [Syn.shift_subst,Syn.subst_shift,subst_labelUpdate]

theorem updated_matrices {D A w z d : PTm n} (h : Γ ⊢[PRAAx] updates D A w z d) :
    Γ ⊢[PRAAx] sameValues D (composition D A (matrices D w d) d) (matrices D z d) d := by
  unfold sameValues
  ipra_enter [hk] with [h] using [subst_updates,subst_scalarCellsEqual,subst_entry,
    subst_composition,subst_matrices,subst_dimension]
  refine label_update _ _ _ _ _ _ hk ?_
  ipra_elim h at (var 0) with [hk] using [updates,subst_labelUpdate]

theorem samples_update {D A w z d i : PTm n} (hd : Γ ⊢[PRAAx] fillingValid D d)
    (h : Γ ⊢[PRAAx] updates D A w z d) (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) :
    Γ ⊢[PRAAx] scalarDot (operator D A d) (samples D w d) (retainedFillingCount D d) i zero ≐
      cell (samples D z d) i zero :=
  (vector_mul D A (matrices D w d) d hd hi).eqTrans
    ((value_equal (updated_matrices h) (decoded_valid D d i hd) (columns_valid D d hd)).eqTrans
      (vector_at D _ d hi).eqSymm)

#print axioms updated_matrices
#print axioms samples_update

end LeanProofs.IPRA.Analysis.GaussianFillingAction
