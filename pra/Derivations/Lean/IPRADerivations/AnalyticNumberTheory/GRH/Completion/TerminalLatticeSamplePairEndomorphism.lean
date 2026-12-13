import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairConjugation

/-! A single equality of coefficient lists checks F(C) = 0 modulo F.
Read the full monic input in descending order, compose it with
C, and retain the quotient for the numerical residual estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.Pairing

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)
open GaussianPolynomialMonicCompanion (monic_length monic_head)
open GaussianPolynomialMonicRemainderSpecialization (sequences_equal_of_entries)
open GaussianRationalHorner (evaluate qmul qmul_canonical)
open GaussianRationalMonicReduction (reducedQuotient reduction_evaluation evaluate_congr)
open GaussianRationalPolynomialBuffers (zeros zeros_evaluation subst_zeros)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianReciprocalHorner (qadd_zero_right)
open RationalGaussianEmbedding (embed_congr)
open RationalPolynomialGaussianEmbedding (coefficient_lookup coefficients_length)
open TerminalEulerQuotient (original subst_original)
open TerminalGeneratorReadback (value)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def monicBody : PTm 2 := TerminalEulerRows.coefficient (var 1) (var 0)
def monic (F m : PTm n) := sequence monicBody (succ m) F
def composite (F C m : PTm n) := compose (monic F m) C (pred m) (succ m)
def degree (m : PTm n) := pred m * succ m
def preserves (F C m : PTm n) :=
  coeffs (reduce F (composite F C m) m (degree m)) m ≐ zeros m
def multiplier (F C m : PTm n) :=
  reducedQuotient (original F m) (coeffs (composite F C m) (succ (degree m))) m (degree m)

ipra_subst monic
ipra_subst composite [subst_compose,subst_monic]
ipra_subst degree
ipra_subst preserves [subst_coeffs,subst_reduce,subst_composite,subst_degree,subst_zeros]
ipra_subst multiplier [subst_original,subst_coeffs,subst_composite,subst_degree]

theorem monic_entry (F m i : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ m)) :
    Γ ⊢[PRAAx] entry (monic F m) i ≐ TerminalEulerRows.coefficient F i := by
  refine (sequence_decode monicBody (x := F) hi).eqTrans ?_
  ipra_eval [monicBody,TerminalEulerRows.subst_coefficient]

theorem monic_coeffs (F m : PTm n) :
    Γ ⊢[PRAAx] coeffs (monic F m) (succ m) ≐ original F m := by
  apply sequences_equal_of_entries
  ipra_enter [hi] using [subst_coeffs,subst_monic,subst_original]
  exact (coefficient_lookup _ _ _ hi).eqTrans
    ((embed_congr (monic_entry _ _ _ hi)).eqTrans (TerminalEulerRows.coefficient_at _ _ _ hi))

theorem factorization (F C m z : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] preserves F C m) :
    Γ ⊢[PRAAx] evaluate (original F m) (value C m z) ≐
      qmul (evaluate (original F m) z) (evaluate (multiplier F C m) z) := by
  have cv : Γ ⊢[PRAAx] value C m z ≐ value C (succ (pred m)) z :=
    evaluate_congr (RationalPolynomialDeterminantTermsGaussianEmbedding.coefficients_congr
      (.eqRefl _) (RationalIntegerNormalization.positive_form hm)) (.eqRefl _)
  have e := substitution (Γ := Γ) (monic F m) C (pred m) (succ m) z
  refine (evaluate_congr (monic_coeffs _ _).eqSymm cv).eqTrans (e.eqSymm.eqTrans ?_)
  have rem := (reduce_coeffs F (composite F C m) m (degree m) hm).eqSymm.eqTrans h
  exact (reduction_evaluation _ _ _ _ _ hm (monic_length _ _ _) (monic_head _ _ _)
    (coefficients_length _ _)).eqTrans
      ((qadd_congr (.eqRefl _) ((evaluate_congr rem (.eqRefl _)).eqTrans (zeros_evaluation _ _))).eqTrans
        (qadd_zero_right _ (qmul_canonical _ _)))

#print axioms monic_entry
#print axioms monic_coeffs
#print axioms factorization

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.Pairing
