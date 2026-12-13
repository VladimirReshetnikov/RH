import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearDegreeExpansion

/-! Appending the most significant radix digit multiplies the exponential
term by the new scalar coefficient, and adds the digit to the total degree. -/

set_option autoImplicit false
set_option maxHeartbeats 1180000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (append subst_append digit_before digit_new)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open TerminalFillingKronecker (totalDegree)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open private degree_counts_at from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingTraceLabelCounts
open private degreeBody degree_body_at from IPRADerivations.Foundations.KroneckerSubstitution

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem exponential_word_before (f : PTm 2) (x b N e v : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] exponentialWord f x b N (append b N e v) ≐ exponentialWord f x b N e := by
  refine GaussianRationalFiniteProduct.product_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] with [hb] using [subst_pairT,subst_append]
  refine (exponential_digit_at _ _ _ _ _).eqTrans
    (Prf.eqTrans ?_ (exponential_digit_at _ _ _ _ _).eqSymm)
  exact GaussianScalarExponentialDiagonal.coefficient_congr (.eqRefl _) (digit_before _ _ _ _ _ hb hi)

theorem exponential_word_append (f : PTm 2) (x b N e v : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (he : Γ ⊢[PRAAx] lt e (pw b N)) (hv : Γ ⊢[PRAAx] lt v b) :
    Γ ⊢[PRAAx] exponentialWord f x b (succ N) (append b N e v) ≐
      qmul (exponentialWord f x b N e) (GaussianScalarExponentialDiagonal.coefficient (inst2 f N x) v) :=
  (exponential_word_next _ _ _ _ _).eqTrans
    (qmul_congr (exponential_word_before _ _ _ _ _ _ hb)
      (GaussianScalarExponentialDiagonal.coefficient_congr (.eqRefl _) (digit_new _ _ _ _ hb he hv)))

theorem total_degree_append (b N e v : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (he : Γ ⊢[PRAAx] lt e (pw b N)) (hv : Γ ⊢[PRAAx] lt v b) :
    Γ ⊢[PRAAx] totalDegree (degreeCounts b (append b N e v) (succ N)) (succ N) ≐
      totalDegree (degreeCounts b e N) N + v := by
  refine (degree_succ _ _).eqTrans (congrAdd ?_ ?_)
  · apply sum_congr_bounded degreeBody degreeBody
    ipra_enter [hi] with [hb] using [subst_degreeCounts,subst_append]
    rw [degree_body_at,degree_body_at]
    exact (degree_counts_at _ _ _ _ (le_trans hi (le_succ_self _))).eqTrans
      ((digit_before _ _ _ _ _ hb hi).eqTrans (degree_counts_at _ _ _ _ hi).eqSymm)
  · exact (degree_counts_at _ _ _ _ (le_refl _)).eqTrans (digit_new _ _ _ _ hb he hv)

#print axioms exponential_word_before
#print axioms exponential_word_append
#print axioms total_degree_append

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
