import IPRADerivations.Core.LogicTactics
import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.RationalDeterminantRemainder
import IPRADerivations.Analysis.Polynomials.Determinants.RationalEmbedding.RationalPolynomialDeterminantGaussianEmbedding
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianPolynomialMonicNorm
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.RationalMonicScalarRemainderSpecialization

/-! Construct the field element from a rational polynomial matrix.
Keep the rational entries as width-one rows, reduce the determinant
by the numerical monic program and read the result at the original
Gaussian embedding. No separate remainder certificate is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.Analysis.RationalScalarRows

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry sequence sequence_length sequence_decode subst_entry subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_congr)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMonicCompanion (rowShape row_shape_at values_lookup)
open GaussianPolynomialMonicNorm (input)
open GaussianRationalHorner (hornerF horner_succ horner_zero)
open GaussianRationalMonicReduction (singleton subst_singleton singleton_lookup singleton_length
  remainder_succ remainder_zero remainderNext subst_remainderNext subst_remainder)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_left qzero_add)
open RationalBivariateGaussianEmbedding (embedded_row_length)
open RationalGaussianEmbedding (embed embed_congr embed_canonical scalarZero)
open RationalMonicScalarRemainderSpecialization (scalarRows subst_scalarRows scalar_remainder)
open RationalPolynomialDeterminantTermsGaussianEmbedding (embeddedTable embedded_shape subst_embeddedTable)
open RationalPolynomialDeterminantGaussianEmbedding (determinant coefficient_embedding subst_determinant)
open RationalPolynomialMonicHornerReductionGaussianEmbedding (remainder_shape width)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup)
open RationalDeterminantRemainder (coefficients)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def body : PTm 2 := singleton (entry (var 1) (var 0))
def rows (F m : PTm n) := sequence body m F
def data (A k d : PTm n) := rows (determinant A k d) (succ (k*d))

def scalar (F m A k d : PTm n) :=
  RationalPolynomialMonicHornerReductionGaussianEmbedding.remainder (rows F m) (data A k d) m zero zero (k*d)

ipra_subst rows [subst_sequence]
ipra_subst data [subst_rows,subst_determinant]

theorem row_at (F m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (rows F m) i ≐ singleton (entry F i) := by
  simpa only [rows,body,inst2,subst_singleton,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
    using sequence_decode body (x := F) hi

theorem cell_at (F m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (rows F m) i zero ≐ entry F i :=
  (entry_congr (row_at F m i hi) (.eqRefl zero)).eqTrans (singleton_lookup _)

theorem shaped (F m : PTm n) : Γ ⊢[PRAAx] rowShape (rows F m) m zero := by
  unfold rowShape
  ipra_enter [hi] using [subst_length,subst_entry,subst_rows]
  exact (congrFst (row_at _ _ _ hi)).eqTrans (singleton_length _)

theorem read_cell (F m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (scalarRows F m) i ≐ embed (cell F i zero) := by
  let M := matrix F m one
  let z : PTm n := embed scalarZero
  have h := embedded_row_length F m one i hi
  have start := (qmul_congr (horner_zero (entry M i) z (Γ := Γ)) (.eqRefl z)).eqTrans (qmul_zero_left _)
  have head : Γ ⊢[PRAAx] entry (entry M i) zero ≐ embed (cell F i zero) :=
    matrix_lookup F m one i zero hi (le_refl one)
  exact (values_lookup M m z i hi).eqTrans
    ((congrAp3 hornerF h (.eqRefl _) (.eqRefl _)).eqTrans
      ((horner_succ _ _ _).eqTrans ((qadd_congr start head).eqTrans (qzero_add _ (embed_canonical _)))))

theorem read (F m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (scalarRows (rows F m) m) i ≐ embed (entry F i) :=
  (read_cell _ _ _ hi).eqTrans (embed_congr (cell_at _ _ _ hi))

#print axioms read_cell

theorem same_remainders (P S T m N : PTm n)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      entry (Syn.shift S) (var 0) ≐ entry (Syn.shift T) (var 0))) :
    Γ ⊢[PRAAx] GaussianRationalMonicReduction.remainder P S m N ≐
      GaussianRationalMonicReduction.remainder P T m N := by
  ipra_induct_upto N using [subst_remainder]
  · exact (remainder_zero _ _ _).eqTrans (remainder_zero _ _ _).eqSymm
  · ipra_step [ih,hi] using [subst_remainder]
    refine (remainder_succ _ _ _ _).eqTrans (Prf.eqTrans ?_ (remainder_succ _ _ _ _).eqSymm)
    ipra_congr (remainderNext (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl _,ih,.eqRefl _,h.allOpen.wk.wk.impE hi] using [subst_remainderNext,Syn.shift]

theorem division_input (F m A k d : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] GaussianPolynomialMonicHornerReduction.input (rows F m) (data A k d) m zero zero (k*d) :=
  .andI hm (.andI (sequence_length _ _ _) (.andI (shaped F m)
    (.andI (sequence_length _ _ _) (shaped _ _))))

theorem ready (F m A k d : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] input (rows F m) (scalar F m A k d) m zero zero := by
  have h := remainder_shape _ _ _ _ _ _ (division_input F m A k d hm)
  have e : Γ ⊢[PRAAx] width zero zero (succ (k*d)) ≐ zero := by unfold width; ipra_ring
  refine .andI hm (.andI (shaped _ _) ?_)
  unfold rowShape
  ipra_enter [hi] with [e] using [width]
  have row := h.allOpen.wk.impE hi
  simp only [Syn.shift,width,PTm.subst_zero,PTm.subst_succ,PTm.subst_add,PTm.subst_mul] at row
  exact row.eqTrans (congrSucc e)

theorem reduced (F m A k d : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] coefficients (scalar F m A k d) m ≐
      RationalDeterminantRemainder.remainder (rows F m) m (embeddedTable A k d) k d := by
  refine (scalar_remainder _ _ _ _ (division_input F m A k d hm)).eqTrans
    (same_remainders _ _ _ _ (succ (k*d)) ?_)
  ipra_enter [hi] using [subst_scalarRows,subst_data,GaussianPolynomialDeterminant.subst_determinant,
    subst_embeddedTable,subst_entry]
  ipra_scope i sh Δ shifting [A,k,d]
  have h : Δ ⊢[PRAAx] le i (k'*d') := (succ_monus_succ _ _).eqSymm.eqTrans hi
  exact (read (determinant A' k' d') (succ (k'*d')) i hi).eqTrans (coefficient_embedding A' k' d' i h)

#print axioms ready
#print axioms reduced

end LeanProofs.IPRA.Analysis.RationalScalarRows
