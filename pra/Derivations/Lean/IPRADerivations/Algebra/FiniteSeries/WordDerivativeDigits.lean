import IPRADerivations.Algebra.FiniteFields.SeparableWord
import IPRADerivations.Algebra.FiniteSeries.SeparableCertificate
import IPRADerivations.Algebra.FiniteSeries.TowerPrescribedPoly

/-! # The packed derivative of a prescribed monic polynomial

The derivative uses the leading digit even when the input sequence
stops immediately after that digit. Packing its coefficients gives
the derivative word, in any base at least two. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Algebra.FiniteFields (pderiv shf_pderiv pderiv_coef_succ pderiv_lt)
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open HeckeColengthMonicResidueRepack (packResidueVector subst_packResidueVector
  pack_residue_vector_lt pack_residue_vector_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a f N : PTm n}

theorem monic_word_seq_coef {i : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) (hf : Γ ⊢[PRAAx] lt f (pw p a))
    (haN : Γ ⊢[PRAAx] lt a N) (hi : Γ ⊢[PRAAx] le i a) :
    Γ ⊢[PRAAx] entry (monicWordSeq p a f N) i ≐ coef p (fullWord p a f) i := by
  have pos := le_trans Common.one_le_two hp
  ipra_cases (lt_or_eq_of_le hi) as [low,top] with [hp,pos,hf,haN]
  · exact (monic_word_seq_low p a f N i (lt_of_lt_of_le low (le_of_lt haN)) low).eqTrans
      (RuntimeWordAppend.digit_before p a f one i pos low).eqSymm
  · ipra_rw [top] using [subst_entry,subst_coef]
    exact (monic_word_seq_top p a f N haN).eqTrans
      (RuntimeWordAppend.digit_new p a f one pos hf hp).eqSymm

theorem pack_derivative_sequence
    (hp : Γ ⊢[PRAAx] le two p) (hf : Γ ⊢[PRAAx] lt f (pw p a))
    (haN : Γ ⊢[PRAAx] lt a N) :
    Γ ⊢[PRAAx] packResidueVector p a (derivativeSequence a (monicWordSeq p a f N)) ≐
      pderiv p a (fullWord p a f) := by
  have pos := le_trans Common.one_le_two hp
  refine word_ext pos (pack_residue_vector_lt _ _ _ pos) (pderiv_lt _ _ _ pos) ?_
  simp only [shf_pderiv]
  ipra_step [hj] with [hp,pos,hf,haN] using
    [subst_packResidueVector,subst_derivativeSequence,subst_monicWordSeq,subst_fullWord,pw]
  have c := monic_word_seq_coef hp hf haN hj
  refine (pack_residue_vector_at _ _ _ _ pos hj).eqTrans ?_
  refine Prf.eqTrans ?_ (pderiv_coef_succ _ _ _ pos hj).eqSymm
  exact congrAp2 remF ((derivative_sequence_at _ _ _ hj).eqTrans
    (congrMul (.eqRefl _) c)) (.eqRefl _)

#print axioms monic_word_seq_coef
#print axioms pack_derivative_sequence

end LeanProofs.IPRA.Algebra.FiniteSeries
