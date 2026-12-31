import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianMonicTraceEuler
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicFormalDerivative
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicOrbitOperator
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicScalarAction
import IPRADerivations.Foundations.SequenceEntries
import IPRADerivations.Core.Chain

/-! # Shifting the formal derivative in a monic quotient

For a monic F of degree m, multiplication by X shifts F′ one place
and subtracts mF. The resulting row is exactly the stored remainder
of the Euler derivative, so the two multiplication matrices agree. -/

set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.Analysis.GaussianMonicTrace

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_congr sequence_eq_of_entries)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicRowsConstantBridge (monicList rowList subst_rowList)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicRowsEulerRows (differentRows subst_differentRows)
open LeanProofs.IPRA.AnalyticNumberTheory.Totatives (sg_lt sg_le)
open GaussianMonicCompanionAction (column column_lookup multiplication_stage_succ scalar_dot)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape values values_congr)
open GaussianPolynomialMultiplicationMatrix (stage stageF slot slot_range slot_complement)
open GaussianRationalNaturalScale (natScale natScale_congr natScale_zero)
open GaussianRationalSyntheticDivision (qsub_congr qmul_congr)
open RationalArithmetic (select_one select_zero)
open RationalBivariateGaussianEmbedding (embedded_row_shape)
open RationalGaussianEmbedding (embed scalarZero)
open RationalMonicAction (action actions)
open RationalMonicVandermondeResidual (coefficientRows)
open RationalSquareComposition (same mul trans)
open private initial_value from IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianMonicTraceRationalShift

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def inputColumn (F G m : PTm n) :=
  column (values (stage (coefficientRows F m) (coefficientRows G m) m zero zero zero)
    m (embed scalarZero)) m

private theorem input_entry (F G m r : PTm n) (hr : Γ ⊢[PRAAx] lt r m) :
    Γ ⊢[PRAAx] GaussianPolynomialDeterminantTerms.cell (inputColumn F G m) r zero ≐
      entry (rowList G m) r :=
  (column_lookup _ m r hr).eqTrans (initial_value (coefficientRows F m) (coefficientRows G m) m (embed scalarZero) r hr)

/-- The constant coefficient inserted by the shift has weight zero. -/
private theorem formal_next (F m r : PTm n) (hF : Γ ⊢[PRAAx] rowShape F m zero) :
    Γ ⊢[PRAAx] GaussianMonicCompanionAction.next (inputColumn F (formalRows F m) m) m r zero ≐
      natScale (monus m (succ r)) (entry (monicList F m) (succ r)) := by
  refine .orE (lt_or_le (succ r) m) ?_ ?_
  · exact (select_one _ _ _ (sg_lt Prf.hyp0)).eqTrans
      ((input_entry F (formalRows F m) m _ Prf.hyp0).eqTrans (formal_entry F m _ hF.wk Prf.hyp0))
  · exact (select_zero _ _ _ (sg_le Prf.hyp0)).eqTrans
      ((natScale_congr Prf.hyp0 (.eqRefl _)).eqTrans (natScale_zero _)).eqSymm

private theorem formal_slot (F m j : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hF : Γ ⊢[PRAAx] rowShape F m zero)
    (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] entry (rowList (orbitRows F (formalRows F m) m one) m) (slot m j) ≐
      entry (rowList (differentRows F m) m) (slot m j) := by
  let G := formalRows F m
  let r := slot m j
  have hr := slot_range m j hj
  have head := (input_entry F G m zero hm).eqTrans (formal_lead F m hm hF)
  have tail := (formal_next F m r hF).eqTrans (natScale_congr (slot_complement m j hj) (.eqRefl _))
  exact ipra_chain [
    (initial_value (coefficientRows F m) (coefficientRows (orbitRows F G m one) m)
      m (embed scalarZero) r hr).eqSymm,
    restart F G m one zero r hm hF (formal_shape F m) hr,
    entry_congr (values_congr (congrAp2 stageF (add_zero one) (.eqRefl _))
      (.eqRefl _) (.eqRefl _)) (.eqRefl _),
    multiplication_stage_succ (coefficientRows F m) (coefficientRows G m) m zero zero zero
      (embed scalarZero) r hm (embedded_row_shape F m zero) (embedded_row_shape G m zero) hr,
    scalar_dot (monicList F m) (inputColumn F G m) m r zero hm hr,
    qsub_congr tail (qmul_congr head (.eqRefl _)),
    euler_difference m j (entry (monicList F m) (succ r)) hj,
    (different_entry F m j hm len hF hj).eqSymm]

theorem formal_orbit (F m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hF : Γ ⊢[PRAAx] rowShape F m zero) :
    Γ ⊢[PRAAx] rowList (orbitRows F (formalRows F m) m one) m ≐ rowList (differentRows F m) m := by
  have e : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      entry (Syn.shift (rowList (orbitRows F (formalRows F m) m one) m)) (var 0) ≐
      entry (Syn.shift (rowList (differentRows F m) m)) (var 0)) := by
    ipra_enter [hr] with [hm,len,hF] using [subst_rowShape,subst_length,subst_rowList,
      subst_orbitRows,subst_formalRows,subst_differentRows]
    ipra_scope r sh Δ
    have s := slot_complement (sh m) r hr
    exact (entry_congr (.eqRefl _) s.eqSymm).eqTrans
      ((formal_slot _ _ _ hm len hF (slot_range _ _ hr)).eqTrans (entry_congr (.eqRefl _) s))
  exact sequence_eq_of_entries _ _ _ _ _ e

theorem formal_shift (F m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hF : Γ ⊢[PRAAx] rowShape F m zero) :
    Γ ⊢[PRAAx] same (mul (orbitOperator F m one) (action F (formalRows F m) m) m)
      (action F (differentRows F m) m) m :=
  trans (shift_action F (formalRows F m) m one hm hF (formal_shape F m))
    (actions F m (orbitRows F (formalRows F m) m one) (differentRows F m) hm
      (formal_orbit F m hm len hF))

#print axioms formal_orbit
#print axioms formal_shift

end LeanProofs.IPRA.Analysis.GaussianMonicTrace
