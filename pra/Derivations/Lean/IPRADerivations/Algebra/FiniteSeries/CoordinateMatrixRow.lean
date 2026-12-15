import IPRADerivations.Algebra.FiniteSeries.CoordinateLinearEvaluation
import IPRADerivations.Algebra.FiniteSeries.MatrixForms

/-! # A packed linear form with rational vector coefficients

Each variable contributes at its own monomial address. Multiplication
by the first basis vector realizes the coefficient action on that
variable without requiring the modular entries to be normalized. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients CoordinateCoefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (pw_one_base)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Analysis.RationalArithmetic (select subst_select select_one select_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def clearedRow (p k m L X A : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶
    clearedTable (Syn.shift p) (Syn.shift k) one (Syn.shift m)
      (entry (Syn.shift X) (var 0)) (entry (Syn.shift A) (var 0)))
ipra_subst clearedRow [Syn.subst_shift,Syn.shift_subst,subst_clearedTable,subst_entry]

theorem cleared_row_at {p k m L X A u : PTm n}
    (h : Γ ⊢[PRAAx] clearedRow p k m L X A) (hu : Γ ⊢[PRAAx] lt u L) :
    Γ ⊢[PRAAx] clearedTable p k one m (entry X u) (entry A u) := by
  ipra_elim h at u with [hu] using [clearedRow,subst_clearedTable,subst_entry]

def coordinateVariableCell (T m d L X i u : PTm n) :=
  select (eqb (wordIndex d L (pw (succ d) u) one) i) (rationalZero m)
    (rationalProduct T m (entry X u) (rationalBasis m zero))
ipra_subst coordinateVariableCell [subst_select,subst_eqb,subst_wordIndex,pw,subst_rationalZero,
  subst_rationalProduct,subst_entry,subst_rationalBasis]

private def coordinateRowData (T m d L X : PTm n) := pairT (pairT (pairT T m) (pairT d L)) X
ipra_subst coordinateRowData

private def cellBody : PTm 2 :=
  let x := fstT (var 1)
  let a := fstT (fstT x)
  let b := sndT (fstT x)
  coordinateVariableCell (fstT a) (sndT a) (fstT b) (sndT b) (sndT x) (sndT (var 1)) (var 0)

private theorem cell_at (T m d L X i u : PTm n) :
    Γ ⊢[PRAAx] inst2 cellBody u (pairT (coordinateRowData T m d L X) i) ≐
      coordinateVariableCell T m d L X i u := by
  ipra_eval [cellBody,coordinateRowData,subst_coordinateVariableCell]

private def rowBody : PTm 2 :=
  let m := sndT (fstT (fstT (var 1)))
  let L := sndT (sndT (fstT (var 1)))
  rationalVectorSum cellBody m L (pairT (var 1) (var 0))

def coordinateMatrixRow (T m d L X : PTm n) :=
  sequence rowBody (wordLength d L) (coordinateRowData T m d L X)
ipra_subst coordinateMatrixRow [subst_sequence,subst_wordLength,subst_coordinateRowData]

private theorem row_at (T m d L X i : PTm n) (hi : Γ ⊢[PRAAx] lt i (wordLength d L)) :
    Γ ⊢[PRAAx] entry (coordinateMatrixRow T m d L X) i ≐
      rationalVectorSum cellBody m L (pairT (coordinateRowData T m d L X) i) := by
  refine (sequence_decode rowBody hi).eqTrans ?_
  ipra_eval [rowBody,coordinateRowData,subst_rationalVectorSum]

variable [Coefficients] [CoordinateCoefficients]

theorem cleared_variable_cell {p k m R S T d L X A i u : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (ht : Γ ⊢[PRAAx] tensorModel (pw p k) m R S T)
    (hu : Γ ⊢[PRAAx] clearedTable p k one m (rationalBasis m zero) (coeffUnit (pw p k) m zero zero))
    (hx : Γ ⊢[PRAAx] clearedRow p k m L X A)
    (hi : Γ ⊢[PRAAx] lt i (wordLength d L)) (hj : Γ ⊢[PRAAx] lt u L) :
    let q := pw p k
    Γ ⊢[PRAAx] clearedTable p k one m (coordinateVariableCell T m d L X i u)
      (coeffMul q m R S (entry A u) (entry (packedVariable q m d L u) i)) := by
  intro q
  unfold coordinateVariableCell packedVariable
  ipra_cases (eq_or_ne (wordIndex d L (pw (succ d) u) one) i) as [e,miss] with [hp,ht,hu,hx,hi,hj]
  · refine cleared_table_congr (select_one _ _ _ (eqb_of_eq e))
      (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_monomial_hit _ _ _ _ _ _ hi e)) ?_
    have h := cleared_tensor_mul hp ht (cleared_row_at hx hj) hu
    ipra_rw [one_mul] at h using [subst_clearedTable]
    exact h
  · refine cleared_table_congr (select_zero _ _ _ (eqb_of_ne miss))
      ((mul_pair_congr _ _ _ _ (.eqRefl _) (jet_monomial_miss _ _ _ _ _ _ hi miss)).eqTrans
        (empty_product _ _ _ _ _)) ?_
    rw [coordinate_zero]
    exact cleared_zero _ _ _ _ _ hp

theorem cleared_form_at {p k m R S T d L X A i : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (ht : Γ ⊢[PRAAx] tensorModel (pw p k) m R S T)
    (hu : Γ ⊢[PRAAx] clearedTable p k one m (rationalBasis m zero) (coeffUnit (pw p k) m zero zero))
    (hx : Γ ⊢[PRAAx] clearedRow p k m L X A) (hi : Γ ⊢[PRAAx] lt i (wordLength d L)) :
    let q := pw p k
    Γ ⊢[PRAAx] clearedTable p k one m (entry (coordinateMatrixRow T m d L X) i)
      (entry (linearForm q m R S (wordLength d L) L A (variableTable q m d L)) i) := by
  intro q
  refine cleared_table_congr (row_at _ _ _ _ _ _ hi) (jet_sum_at formBody _ _ _ _ _ _ hi) ?_
  rw [coordinate_sum]
  refine cleared_vector_sum _ _ _ _ _ _ _ _ _ hp ?_
  unfold q clearedSummands
  ipra_enter [hj] with [hp,ht,hu,hx,hi] using [subst_prime,subst_tensorModel,subst_clearedRow,subst_coeffUnit,
    subst_clearedTable,subst_rationalBasis,subst_coordinateRowData,subst_formData,subst_wordLength,subst_variableTable,pw]
  ipra_scope u sh Δ shifting [p,k,m,d,L]
  refine cleared_table_congr (cell_at _ _ _ _ _ _ _)
    ((jet_slice_at formBody _ _ _).eqTrans ((entry_congr (form_at _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans
      (jet_act_at _ _ _ _ _ _ _ _ hi))) ?_
  ipra_rw [variable_at (pw p' k') m' d' L' u hj] using [subst_clearedTable,subst_coeffMul,subst_entry]
  exact cleared_variable_cell hp ht hu hx hi hj

theorem cleared_matrix_row {p k m R S T d L X M h : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (ht : Γ ⊢[PRAAx] tensorModel (pw p k) m R S T)
    (hu : Γ ⊢[PRAAx] clearedTable p k one m (rationalBasis m zero) (coeffUnit (pw p k) m zero zero))
    (hx : Γ ⊢[PRAAx] clearedRow p k m L (entry X h) (entry M h)) :
    Γ ⊢[PRAAx] clearedWords p k one m d L (coordinateMatrixRow T m d L (entry X h))
      (networkForm (pw p k) m R S d L M h) := by
  refine .andI (network_form_support _ _ _ _ _ _ _ _) ?_
  ipra_enter [hi] with [hp,ht,hu,hx] using [subst_prime,subst_tensorModel,subst_clearedRow,subst_coeffUnit,
    subst_clearedTable,subst_rationalBasis,subst_coordinateMatrixRow,subst_networkForm,subst_entry,pw]
  ipra_rw [pw_one_base] using [subst_clearedTable]
  exact cleared_form_at hp ht hu hx hi

#print axioms cleared_row_at
#print axioms cleared_variable_cell
#print axioms cleared_form_at
#print axioms cleared_matrix_row

end LeanProofs.IPRA.Algebra.FiniteSeries
