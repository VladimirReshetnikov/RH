import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CoprimeStagesSplit

/-!
# Separability: `Φ_d` is coprime to `P_d` and to `X^g − 1` for every proper divisor `g` of `d`

Notation: `d = D+1 ≥ 2`, `Φ_d = phi d`, `P_d = divisorMonic D` (the computed divisor product),
`[A](z)` the value of a Gaussian list at `z`, `split d g d = ∏_{e ∣ d, e < d, e ∤ g} Φ_e`
(`CoprimeStagesSplit`). The explicit Bezout lists are

* `sepPhi D = (X·P_d')/d` (the Euler list of `P_d`, scaled by `1/d`), and
  `sepP D = (X·H')/d − H` (`GaussianPowerFactorBezout.leftWitness`) for the computed quotient `H` of
  `X^d − 1` by `P_d`;
* `coB D G = sepP D · split d g d` for `g = G+1`.

Proved, for arbitrary terms:

* `divisor_degree_positive`: `deg P_d ≥ 1` for `d ≥ 2` (`deg Φ_d = φ(d) < d`);
* `separable`: **from `cyclotomicExact d` and `d ≥ 2`, `sepPhi·Φ_d + sepP·P_d = 1` at every point**
  (the Euler identity of `X^d − 1 = P_d·H`, `GaussianPowerFactorMonicQuotient.bezout_of_zero_remainder`,
  and `H = Φ_d` at every point);
* `coprime_binomial`: **for `1 ≤ g < d`, `g ∣ d`: `sepPhi·Φ_d + coB·(X^g − 1) = 1` at every point**
  (`P_d = (X^g − 1)·split d g d`, `CoprimeStagesSplit.divisor_binomial`).

Nothing is assumed beyond the displayed hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CoprimeStagesSeparable

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qmul evaluate)
open GaussianRationalSyntheticDivision (qone)
open GaussianExactMonicSampleSeparation (bezoutIdentity)
open GaussianPowerFactorBezout (leftWitness right_witness_evaluation)
open GaussianPowerFactorMonicQuotient (bezout_of_zero_remainder)
open GaussianRationalEulerDerivative (eulerCoefficients euler_evaluation)
open GaussianRationalCoefficientScaling (scaled evaluation_linearity)
open GaussianGammaHarmonicIncrement (reciprocalPoint)
open CyclotomicRowsConstantBridge (monic_list_length monic_list_lead)
open CyclotomicExactDivides (exactAt cyclotomicExact divisorMonic divisorDegree exactQuotient exact_at_of
  positive_value positive_divisor zero_case_degree)
open CyclotomicCompositeValues (phi_degree_positive)
open CoprimeStagesLists (mul mul_value)
open CoprimeStagesProducts (phi exact_mono)
open CoprimeStagesSplit (split divisor_binomial)

local notation "binomial" => GaussianRationalPowerMinusOne.polynomial
local notation "derivative" => GaussianRationalHornerDerivative.evaluate

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The Bezout lists -/

/-- `(X·P_d')/d`, the coefficient of `Φ_d`. -/
def sepPhi (D : PTm n) : PTm n :=
  scaled (eulerCoefficients (divisorMonic D) (divisorDegree D)) (reciprocalPoint D)

/-- `(X·H')/d − H`, the coefficient of `P_d`. -/
def sepP (D : PTm n) : PTm n := leftWitness (exactQuotient D) (succ (succ D)) D

/-- The coefficient of `X^g − 1`, `g = G+1`. -/
def coB (D G : PTm n) : PTm n := mul (sepP D) (split (succ D) (succ G) (succ D))

ipra_subst sepPhi
ipra_subst sepP
ipra_subst coB

/-! ### Degree of `P_d` -/

theorem divisor_degree_positive (D : PTm n) (h2 : Γ ⊢[PRAAx] le two (succ D)) :
    Γ ⊢[PRAAx] le one (divisorDegree D) := by
  ipra_cases zero_or_succ (divisorDegree D) as [h0, hpos] with [h2]
  · exact lt_irrefl (succ D) _ (lt_congr
      ((CyclotomicExactDegree.cyclotomic_degree_phi (succ D) (zero_lt_succ _)).eqSymm.eqTrans
        (zero_case_degree D h0)) (.eqRefl _) (TotientCorollaries.phi_lt h2))
  · exact positive_divisor D hpos

/-! ### Separability -/

theorem bezout_at_point {C P Q : PTm n} (z : PTm n) (h : Γ ⊢[PRAAx] bezoutIdentity C P Q) :
    Γ ⊢[PRAAx] qadd (qmul (evaluate P z) (evaluate C z)) (qmul (evaluate Q z) (derivative C z)) ≐ qone := by
  simpa only [bezoutIdentity, Fm.subst_eq, GaussianRationalHorner.subst_qadd, GaussianRationalHorner.subst_qmul,
    GaussianRationalHorner.subst_evaluate, GaussianRationalHornerDerivative.subst_evaluate,
    GaussianRationalSyntheticDivision.subst_qone, Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero] using h.allE z

/-- **Separability of `X^d − 1`**: `sepPhi·Φ_d + sepP·P_d = 1` at every point. -/
theorem separable (D z : PTm n) (hExact : Γ ⊢[PRAAx] cyclotomicExact (succ D))
    (h2 : Γ ⊢[PRAAx] le two (succ D)) :
    Γ ⊢[PRAAx] qadd (qmul (evaluate (sepPhi D) z) (evaluate (phi (succ D)) z))
      (qmul (evaluate (sepP D) z) (evaluate (divisorMonic D) z)) ≐ qone := by
  let m := divisorDegree D
  have hk : Γ ⊢[PRAAx] exactAt D := exact_at_of (succ D) D hExact (le_refl _)
  have hm : Γ ⊢[PRAAx] le one m := divisor_degree_positive D h2
  have hF : Γ ⊢[PRAAx] Foundations.SequenceComposition.length (divisorMonic D) ≐ succ m := monic_list_length _ _
  have bz : Γ ⊢[PRAAx] qadd (qmul (evaluate (sepP D) z) (evaluate (divisorMonic D) z))
      (qmul (evaluate (GaussianPowerFactorBezout.rightWitness (exactQuotient D) D) z)
        (derivative (divisorMonic D) z)) ≐ qone :=
    bezout_at_point z (bezout_of_zero_remainder (divisorMonic D) m D hm hF (monic_list_lead _ _) hk)
  have hv : Γ ⊢[PRAAx] evaluate (exactQuotient D) z ≐ evaluate (phi (succ D)) z :=
    positive_value D hk (phi_degree_positive (succ D) (zero_lt_succ _)) (Common.pos_of_one_le hm) z
  have sv : Γ ⊢[PRAAx] evaluate (sepPhi D) z ≐ qmul (reciprocalPoint D) (qmul z (derivative (divisorMonic D) z)) := by
    refine (evaluation_linearity _ _ z).eqTrans ?_
    ipra_gauss_eq with [euler_evaluation (divisorMonic D) m z hF]
  have rv : Γ ⊢[PRAAx] evaluate (GaussianPowerFactorBezout.rightWitness (exactQuotient D) D) z ≐
      qmul (reciprocalPoint D) (qmul (evaluate (phi (succ D)) z) z) := by
    refine (right_witness_evaluation (exactQuotient D) D z).eqTrans ?_
    ipra_gauss_eq with [hv]
  refine Prf.eqTrans ?_ bz
  ipra_gauss_eq with [sv, rv]

/-- **`Φ_d` is coprime to `X^g − 1`** for a proper divisor `g = G+1` of `d = D+1`. -/
theorem coprime_binomial (D G z : PTm n) (hExact : Γ ⊢[PRAAx] cyclotomicExact (succ D))
    (hlt : Γ ⊢[PRAAx] lt (succ G) (succ D)) (hdiv : Γ ⊢[PRAAx] rem (succ D) (succ G) ≐ zero) :
    Γ ⊢[PRAAx] qadd (qmul (evaluate (sepPhi D) z) (evaluate (phi (succ D)) z))
      (qmul (evaluate (coB D G) z) (evaluate (binomial (succ G)) z)) ≐ qone := by
  unfold coB
  refine Prf.eqTrans ?_ (separable D z hExact (by ipra_le!))
  ipra_gauss_eq with [mul_value (sepP D) (split (succ D) (succ G) (succ D)) z,
    divisor_binomial D G z (exact_mono (succ D) D hExact (le_succ_self _)) hlt hdiv]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CoprimeStagesSeparable
