import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianPolynomialMultiplicationMatrix
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.MonicReduction.GaussianRationalMonicSameDegree
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicRowsEulerRows

/-! # Coefficients of the reduced Euler derivative

For a monic polynomial of degree m the remainder of X F′ is X F′ − m F.
At power j its coefficient is therefore −(m−j) times the original
coefficient. The same formula applies to the stored rational rows. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis.GaussianMonicTrace

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialMonicCompanion (rowShape)
open GaussianPolynomialMultiplicationMatrix (slot slot_range slot_complement)
open GaussianRationalHorner (qadd qmul ofGaussian_canonical)
open GaussianRationalMetric (qsub qnegative)
open GaussianRationalEulerDerivative (eulerCoefficients euler_length euler_coefficient)
open GaussianRationalMonicReduction (reducedRemainder)
open GaussianRationalMonicSameDegree (coefficient)
open GaussianRationalNaturalScale (naturalPoint natScale natScale_add natScale_as_product natScale_congr)
open GaussianRationalSyntheticDivision (qone qmul_congr qsub_congr qadd_congr)
open GaussianReciprocalHorner (qmul_one_right)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicRowsConstantBridge
  (monicList rowList entries_at monic_list_length monic_list_lead)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicRowsEulerRows
  (differentRows different_match)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem cancel_left (u v : PTm n) :
    Γ ⊢[PRAAx] qsub u (qadd u v) ≐ qnegative v := by
  ipra_gauss_eq

theorem euler_difference (m j v : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] qsub (natScale j v) (qmul (naturalPoint m) v) ≐
      qnegative (qmul (naturalPoint (monus m j)) v) := by
  have h : Γ ⊢[PRAAx] qmul (naturalPoint m) v ≐
      qadd (natScale j v) (qmul (naturalPoint (monus m j)) v) :=
    (natScale_as_product m v).eqSymm.eqTrans
      ((natScale_congr (eq_add_of_le (le_of_lt hj)) (.eqRefl _)).eqTrans
        ((natScale_add _ _ _).eqTrans (qadd_congr (.eqRefl _) (natScale_as_product _ _))))
  exact (qsub_congr (.eqRefl _) h).eqTrans (cancel_left _ _)

theorem reduced_euler_entry (C m j : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length C ≐ succ m) (lead : Γ ⊢[PRAAx] entry C zero ≐ qone)
    (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] entry (reducedRemainder C (eulerCoefficients C m) m m) (slot m j) ≐
      qnegative (qmul (naturalPoint (monus m j)) (entry C (succ (slot m j)))) := by
  have top : Γ ⊢[PRAAx] entry (eulerCoefficients C m) zero ≐ naturalPoint m :=
    (euler_coefficient C m _ (Common.one_le_succ m)).eqTrans
      ((natScale_congr (monus_zero m) lead).eqTrans ((natScale_as_product _ _).eqTrans
        (qmul_one_right _ (ofGaussian_canonical _ _ (le_refl one)))))
  have hi := slot_range m j hj
  have at_j := (euler_coefficient C m (succ (slot m j)) (Order.succ_le_succ hi)).eqTrans
    (natScale_congr (slot_complement m j hj) (.eqRefl _))
  exact (coefficient C _ m _ hm len lead (euler_length C m) hi).eqTrans
    ((qsub_congr at_j (qmul_congr top (.eqRefl _))).eqTrans (euler_difference _ _ _ hj))

theorem different_entry (F m j : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (shape : Γ ⊢[PRAAx] rowShape F m zero)
    (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] entry (rowList (differentRows F m) m) (slot m j) ≐
      qnegative (qmul (naturalPoint (monus m j)) (entry (monicList F m) (succ (slot m j)))) :=
  (entries_at _ _ _ _ (different_match F m hm len shape) (slot_range m j hj)).eqTrans
    (reduced_euler_entry _ m j hm (monic_list_length F m) (monic_list_lead F m) hj)

#print axioms euler_difference
#print axioms reduced_euler_entry
#print axioms different_entry

end LeanProofs.IPRA.Analysis.GaussianMonicTrace
