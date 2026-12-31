import IPRADerivations.Analysis.Polynomials.Horner.GaussianReciprocalHorner
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicProgramBinomialRows

/-! # The formal derivative of a monic polynomial in descending order

The m+1 rows for X F′ end with a zero constant term. Running the
same coefficient program for just m rows gives F′ directly. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.GaussianMonicTrace

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicRowsConstantBridge
  (rowList monicList entries_at monic_list_lead)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicRowsEulerRows
  (eulerBody eulerRows euler_rows_shape euler_rows_integer euler_rows_match)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicRowsIntegerCompanion
  (integerRows integer_row_at)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicRowsIntegerScalars (entries_congr)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicProgramBinomialRows (row_list_entry)
open GaussianPolynomialMonicCompanion (rowShape row_shape_at)
open GaussianRationalNaturalScale (natScale natScale_as_product natScale_congr naturalPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def formalRows (F m : PTm n) := sequence eulerBody m (pairT F m)

ipra_subst formalRows

theorem formal_length (F m : PTm n) : Γ ⊢[PRAAx] length (formalRows F m) ≐ m :=
  sequence_length _ _ _

theorem formal_row (F m r : PTm n) (hr : Γ ⊢[PRAAx] lt r m) :
    Γ ⊢[PRAAx] entry (formalRows F m) r ≐ entry (eulerRows F m) r :=
  (sequence_decode eulerBody hr).eqTrans (sequence_decode eulerBody (le_trans hr (le_succ_self m))).eqSymm

theorem formal_shape (F m : PTm n) : Γ ⊢[PRAAx] rowShape (formalRows F m) m zero := by
  unfold rowShape
  ipra_enter [hr]
  exact (congrFst (formal_row _ _ _ hr)).eqTrans
    (row_shape_at _ _ _ _ (euler_rows_shape _ _) (le_trans hr (le_succ_self _)))

theorem formal_integer (F m : PTm n) (hF : Γ ⊢[PRAAx] rowShape F m zero)
    (hI : Γ ⊢[PRAAx] integerRows F m zero) :
    Γ ⊢[PRAAx] integerRows (formalRows F m) m zero := by
  unfold integerRows
  ipra_enter [hr] with [hF,hI]
  exact entries_congr (formal_row _ _ _ hr).eqSymm (.eqRefl _)
    (integer_row_at _ _ _ _ (euler_rows_integer _ _ hF hI) (le_trans hr (le_succ_self _)))

theorem formal_match (F m r : PTm n) (hr : Γ ⊢[PRAAx] lt r m) :
    Γ ⊢[PRAAx] entry (rowList (formalRows F m) m) r ≐ entry (rowList (eulerRows F m) (succ m)) r :=
  (row_list_entry _ _ _ hr).eqTrans
    ((RationalGaussianEmbedding.embed_congr (entry_congr (formal_row F m r hr) (.eqRefl _))).eqTrans
      (row_list_entry _ _ _ (le_trans hr (le_succ_self m))).eqSymm)

theorem formal_entry (F m r : PTm n) (hF : Γ ⊢[PRAAx] rowShape F m zero)
    (hr : Γ ⊢[PRAAx] lt r m) :
    Γ ⊢[PRAAx] entry (rowList (formalRows F m) m) r ≐ natScale (monus m r) (entry (monicList F m) r) := by
  have h := le_trans hr (le_succ_self m)
  exact (formal_match F m r hr).eqTrans ((entries_at _ _ _ r (euler_rows_match F m hF) h).eqTrans
    (GaussianRationalEulerDerivative.euler_coefficient _ _ _ h))

theorem formal_lead (F m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hF : Γ ⊢[PRAAx] rowShape F m zero) :
    Γ ⊢[PRAAx] entry (rowList (formalRows F m) m) zero ≐ naturalPoint m :=
  (formal_entry F m zero hF hm).eqTrans
    ((natScale_congr (monus_zero m) (monic_list_lead F m)).eqTrans
      ((natScale_as_product _ _).eqTrans
        (GaussianReciprocalHorner.qmul_one_right _ (GaussianRationalHorner.ofGaussian_canonical _ _ (le_refl one)))))

#print axioms subst_formalRows
#print axioms formal_length
#print axioms formal_row
#print axioms formal_shape
#print axioms formal_integer
#print axioms formal_match
#print axioms formal_entry
#print axioms formal_lead

end LeanProofs.IPRA.Analysis.GaussianMonicTrace
