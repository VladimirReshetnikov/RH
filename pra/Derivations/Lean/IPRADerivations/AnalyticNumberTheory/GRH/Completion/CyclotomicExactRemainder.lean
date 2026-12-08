import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicProgramCofactor

/-!
# Zero remainder from a factorization of `X^(k+1) − 1`

Notation: `W` is a Gaussian coefficient list of length `e+1` with leading coefficient one (a monic
polynomial of degree `e ≥ 1`), `binomial (k+1)` the Gaussian list of `X^(k+1) − 1`.
`GaussianPowerFactorMonicQuotient.zeroRemainder W e k` is the code equality
`reducedRemainder W (X^(k+1) − 1) e (k+1) = zeros e`: the remainder computed by the monic division
is literally the list of `e` zero codes.

Proved, for arbitrary terms:

* `sequence_ext`: two lists that are equal to `sequence` codes of the same length and have equal
  entries below that length are equal codes;
* `decomposition_point`, `remainder_entries`: if `X^(k+1) − 1 = W·C` at every point, the computed
  quotient and remainder and the pair `(C, 0)` decompose the same polynomial modulo `W`, so the
  computed remainder has the coefficients of `zeros e`
  (`GaussianRationalMonicRemainderUniqueness.remainder_coefficients_unique_lengths`);
* `zero_remainder_of_factor`: **if `X^(k+1) − 1 = W·C` at every point, then `zeroRemainder W e k`.**

Hypotheses: `1 ≤ e`, `length W = e+1`, `W_0 = 1`, `length C = c+1`, and the factorization at every
Gaussian point (an object formula `∀z`). Nothing else.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicExactRemainder

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero qadd qmul evaluate)
open GaussianRationalSyntheticDivision (qone qadd_congr qmul_congr)
open GaussianRationalMonicReduction (reducedQuotient reducedRemainder reduction_evaluation)
open GaussianRationalMonicRemainderUniqueness (sameDecomposition remainder_coefficients_unique_lengths)
open GaussianRationalPolynomialBuffers (zeros zeros_length zeros_evaluation)
open GaussianPowerFactorMonicQuotient (zeroRemainder)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr sequence_congr_bounded)

local notation "binomial" => GaussianRationalPowerMinusOne.polynomial

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Equal lists -/

/-- **List extensionality for generated lists.** -/
theorem sequence_ext (f g : PTm 2) (N x y A B : PTm n)
    (hA : Γ ⊢[PRAAx] A ≐ sequence f N x) (hB : Γ ⊢[PRAAx] B ≐ sequence g N y)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      entry (Syn.shift A) (var 0) ≐ entry (Syn.shift B) (var 0))) :
    Γ ⊢[PRAAx] A ≐ B := by
  refine hA.eqTrans ((sequence_congr_bounded f g N x y ?_).eqTrans hB.eqSymm)
  have rule := h.allOpen
  ipra_enter [hi] with [hA, hB]
  exact (sequence_decode f hi).eqSymm.eqTrans ((entry_congr hA.eqSymm (.eqRefl _)).eqTrans
    ((Prf.impE rule.wk hi).eqTrans ((entry_congr hB (.eqRefl _)).eqTrans (sequence_decode g hi))))

/-! ### The two decompositions -/

theorem decomposition_point (W C e k z : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (hW : Γ ⊢[PRAAx] length W ≐ succ e) (lead : Γ ⊢[PRAAx] entry W zero ≐ qone)
    (factor : Γ ⊢[PRAAx] evaluate (binomial (succ k)) z ≐ qmul (evaluate W z) (evaluate C z)) :
    Γ ⊢[PRAAx] qadd (qmul (evaluate W z) (evaluate (reducedQuotient W (binomial (succ k)) e (succ k)) z))
        (evaluate (reducedRemainder W (binomial (succ k)) e (succ k)) z) ≐
      qadd (qmul (evaluate W z) (evaluate C z)) (evaluate (zeros e) z) :=
  (reduction_evaluation W (binomial (succ k)) e (succ k) z he hW lead
    (GaussianRationalPowerMinusOne.polynomial_length (succ k))).eqSymm.eqTrans
    (factor.eqTrans ((GaussianReciprocalHorner.qadd_zero_right _
      (GaussianRationalHorner.qmul_canonical _ _)).eqSymm.eqTrans
        (qadd_congr (.eqRefl _) (zeros_evaluation e z).eqSymm)))

theorem same_decomposition (W C e k : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (hW : Γ ⊢[PRAAx] length W ≐ succ e) (lead : Γ ⊢[PRAAx] entry W zero ≐ qone)
    (factor : Γ ⊢[PRAAx] .all (evaluate (binomial (succ (Syn.shift k))) (var 0) ≐
      qmul (evaluate (Syn.shift W) (var 0)) (evaluate (Syn.shift C) (var 0)))) :
    Γ ⊢[PRAAx] sameDecomposition W (reducedQuotient W (binomial (succ k)) e (succ k)) C
      (reducedRemainder W (binomial (succ k)) e (succ k)) (zeros e) := by
  have point := factor.allOpen
  unfold sameDecomposition
  ipra_enter with [he, hW, lead] using [GaussianRationalPowerMinusOne.subst_polynomial]
  exact decomposition_point (Syn.shift W) (Syn.shift C) (Syn.shift e) (Syn.shift k) (var 0) he hW lead point

/-- The computed remainder has the coefficients of the zero list. -/
theorem remainder_entries (W C e c k : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (hW : Γ ⊢[PRAAx] length W ≐ succ e) (lead : Γ ⊢[PRAAx] entry W zero ≐ qone)
    (hC : Γ ⊢[PRAAx] length C ≐ succ c)
    (factor : Γ ⊢[PRAAx] .all (evaluate (binomial (succ (Syn.shift k))) (var 0) ≐
      qmul (evaluate (Syn.shift W) (var 0)) (evaluate (Syn.shift C) (var 0)))) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift e) ⟶
      entry (Syn.shift (reducedRemainder W (binomial (succ k)) e (succ k))) (var 0) ≐
        entry (Syn.shift (zeros e)) (var 0)) :=
  remainder_coefficients_unique_lengths W (reducedQuotient W (binomial (succ k)) e (succ k)) C
    (reducedRemainder W (binomial (succ k)) e (succ k)) (zeros e) e (succ (succ k)) c hW lead
    (GaussianRationalMonicReduction.quotient_length _ _ _ _) hC
    (GaussianRationalMonicReduction.remainder_length _ _ _ _) (zeros_length e)
    (GaussianRationalMonicReduction.remainder_canonical _ _ _ _)
    (GaussianRationalMonicReduction.zeros_canonical e)
    (same_decomposition W C e k he hW lead factor)

/-! ### The zero remainder -/

/-- **Zero remainder from a factorization.** If `X^(k+1) − 1 = W·C` at every point, `W` monic of
degree `e ≥ 1`, then the monic division of `X^(k+1) − 1` by `W` leaves the zero remainder. -/
theorem zero_remainder_of_factor (W C e c k : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (hW : Γ ⊢[PRAAx] length W ≐ succ e) (lead : Γ ⊢[PRAAx] entry W zero ≐ qone)
    (hC : Γ ⊢[PRAAx] length C ≐ succ c)
    (factor : Γ ⊢[PRAAx] .all (evaluate (binomial (succ (Syn.shift k))) (var 0) ≐
      qmul (evaluate (Syn.shift W) (var 0)) (evaluate (Syn.shift C) (var 0)))) :
    Γ ⊢[PRAAx] zeroRemainder W e k :=
  sequence_ext _ _ e _ _ (reducedRemainder W (binomial (succ k)) e (succ k)) (zeros e)
    (GaussianRationalMonicReduction.remainder_succ W (binomial (succ k)) e (succ k)) (.eqRefl _)
    (remainder_entries W C e c k he hW lead hC factor)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicExactRemainder
