import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullColumnRange
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantMultiplication
import IPRADerivations.Analysis.LinearAlgebra.Determinants.Expansions.GaussianScalarDeterminantTranspose
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantColumnScaling

/-! The two sums in the column substitution use the same three factors.
The source matrix X, direction table Y and transposed change of
directions T may have arbitrary entries. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qzero subst_qzero qmul subst_qmul)
open RationalArithmetic (select select_zero select_one subst_select)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalFiberVandermonde (table subst_table table_lookup table_row_length)
open GaussianRationalMatrixFiniteSums (scalarDot subst_scalarDot scalarData subst_scalarData
  scalar_body_at productBody productData subst_productData product_body_at matrixProduct
  subst_matrixProduct product_lookup)
open GaussianRationalFiniteSum (sum_congr_bounded multiply_body_at sum_multiply)
open GaussianRationalFubini (row column rowFirst columnFirst row_entry column_entry
  row_sum_at column_sum_at fubini)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open GaussianScalarDeterminantTranspose (scalar_det_transpose)
open GaussianScalarDeterminantMultiplication (scalar_det_multiply)
open GaussianRationalFiniteProduct (qprod subst_qprod)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def minorData (X Y T b k : PTm n) := pairT X (pairT Y (pairT T (pairT b k)))
ipra_subst minorData

def directionTerm : PTm 3 :=
  let x := var 2
  let y := sndT x
  let t := sndT y
  let p := sndT t
  qmul (cell (fstT x) (fstT p) (var 0))
    (qmul (cell (fstT y) (var 0) (var 1)) (cell (fstT t) (var 1) (sndT p)))

theorem direction_term_at (X Y T b k a j : PTm n) :
    Γ ⊢[PRAAx] inst3 directionTerm a j (minorData X Y T b k) ≐
      qmul (cell X b a) (qmul (cell Y a j) (cell T j k)) := by
  simp only [directionTerm,inst3,subst_qmul,subst_cell,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons]
  unfold minorData
  have t := snd_pair (Γ := Γ) X (pairT Y (pairT T (pairT b k)))
  apply qmul_congr
  · exact entry_congr (entry_congr (fst_pair _ _) t.sndE.sndE.fstE) (.eqRefl _)
  apply qmul_congr
  · exact entry_congr (entry_congr t.fstE (.eqRefl _)) (.eqRefl _)
  · exact entry_congr (entry_congr t.sndE.fstE (.eqRefl _)) t.sndE.sndE.sndE

/-- The sequence decoder repeats its last entry beyond the row.
Append a zero so unused direction slots have zero weight, even at height zero. -/
def terminalDirection : PTm 3 :=
  select (eqb (var 1) (sndT (sndT (var 2)))) productBody qzero

def newDirections (Y G m h : PTm n) :=
  table terminalDirection m (succ h) (productData Y (transpose G h h) h)
ipra_subst newDirections

theorem terminal_direction_at (Y T h a k : PTm n) :
    Γ ⊢[PRAAx] Syn.subst ![a,k,productData Y T h] terminalDirection ≐
      select (eqb k h) (scalarDot Y T h a k) qzero := by
  simp only [terminalDirection,subst_select,subst_eqb,subst_sndT,Syn.subst_var,
    Matrix.cons_val_one,Matrix.cons_val_two,subst_qzero]
  have v : Γ ⊢[PRAAx] sndT (sndT (productData Y T h)) ≐ h := (snd_pair _ _).sndE
  ipra_rw [v,product_body_at Y T h a k] using [subst_select,subst_eqb]

theorem new_direction_at (Y G m h a k : PTm n) (ha : Γ ⊢[PRAAx] lt a m)
    (hk : Γ ⊢[PRAAx] lt k h) :
    Γ ⊢[PRAAx] cell (newDirections Y G m h) a k ≐ scalarDot Y (transpose G h h) h a k := by
  have ne : Γ ⊢[PRAAx] neg (k ≐ h) :=
    .impI (lt_irrefl h _ (lt_congr Prf.hyp0 (.eqRefl _) hk.wk))
  refine (table_lookup _ _ _ _ _ _ ha (le_trans hk (le_succ_self h))).eqTrans ?_
  exact (terminal_direction_at _ _ _ _ _).eqTrans (select_zero _ _ _ (eqb_of_ne ne))

theorem new_direction_outside (Y G m h a k : PTm n) (ha : Γ ⊢[PRAAx] lt a m)
    (hk : Γ ⊢[PRAAx] le h k) : Γ ⊢[PRAAx] cell (newDirections Y G m h) a k ≐ qzero := by
  let D := newDirections Y G m h
  have len : Γ ⊢[PRAAx] fstT (entry D a) ≐ succ h := table_row_length _ _ _ _ _ ha
  have top : Γ ⊢[PRAAx] monus (fstT (entry D a)) (succ k) ≐ monus (fstT (entry D a)) (succ h) :=
    (le_congr len.eqSymm (.eqRefl _) (Common.succ_le_succ hk)).eqTrans
      (le_congr len.eqSymm (.eqRefl _) (le_refl (succ h))).eqSymm
  have last : Γ ⊢[PRAAx] cell D a k ≐ cell D a h :=
    congrFst (congrAp2 _ top (.eqRefl _))
  refine last.eqTrans ((table_lookup _ _ _ _ _ _ ha (le_refl _)).eqTrans ?_)
  exact (terminal_direction_at _ _ _ _ _).eqTrans (select_one _ _ _ (eqb_of_eq (.eqRefl _)))

#print axioms direction_term_at
#print axioms terminal_direction_at
#print axioms new_direction_at
#print axioms new_direction_outside

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
