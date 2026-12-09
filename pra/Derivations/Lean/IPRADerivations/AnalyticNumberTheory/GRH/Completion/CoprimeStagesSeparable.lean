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
open GaussianRationalSyntheticDivision (qone qadd_congr qmul_congr)
open GaussianReciprocalHorner (qmul_associative qadd_commutative)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianExactMonicSampleSeparation (bezoutIdentity)
open GaussianPowerFactorBezout (leftWitness rightWitness right_witness_evaluation)
open GaussianPowerFactorMonicQuotient (bezout_of_zero_remainder)
open GaussianRationalEulerDerivative (eulerCoefficients euler_evaluation)
open GaussianRationalCoefficientScaling (scaled evaluation_linearity)
open GaussianGammaHarmonicIncrement (reciprocalPoint)
open CyclotomicRowsConstantBridge (monic_list_length monic_list_lead)
open CyclotomicProgramTable (cyclotomicDegree)
open CyclotomicExactDivides (exactAt cyclotomicExact divisorMonic divisorDegree exactQuotient exact_at_of
  positive_value positive_divisor zero_case_degree)
open CyclotomicCompositeValues (phi_degree_positive)
open CoprimeStagesLists (mul mul_value mul_left_comm subst_mul)
open CoprimeStagesProducts (phi exact_mono subst_phi)
open CoprimeStagesSplit (split divisor_binomial subst_split)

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
  refine .orE (zero_or_succ (divisorDegree D)) ?_ ?_
  · let Δ := (divisorDegree D ≐ zero) :: Γ
    have e1 : Δ ⊢[PRAAx] cyclotomicDegree (succ D) ≐ succ D := zero_case_degree D Prf.hyp0
    have e2 : Δ ⊢[PRAAx] cyclotomicDegree (succ D) ≐ Totient.phi (succ D) :=
      CyclotomicExactDegree.cyclotomic_degree_phi (succ D) (zero_lt_succ _)
    have l : Δ ⊢[PRAAx] lt (Totient.phi (succ D)) (succ D) := TotientCorollaries.phi_lt h2.wk
    exact lt_irrefl (succ D) _ (lt_congr (e2.eqSymm.eqTrans e1) (.eqRefl _) l)
  · exact positive_divisor D Prf.hyp0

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
  let F := divisorMonic D
  let m := divisorDegree D
  let H := exactQuotient D
  let r := reciprocalPoint D
  have hk : Γ ⊢[PRAAx] exactAt D := exact_at_of (succ D) D hExact (le_refl _)
  have hm : Γ ⊢[PRAAx] le one m := divisor_degree_positive D h2
  have hDs : Γ ⊢[PRAAx] m ≐ succ (pred m) := Common.pos_of_one_le hm
  have he : Γ ⊢[PRAAx] le one (cyclotomicDegree (succ D)) := phi_degree_positive (succ D) (zero_lt_succ _)
  have hF : Γ ⊢[PRAAx] Foundations.SequenceComposition.length F ≐ succ m := monic_list_length _ _
  have bz : Γ ⊢[PRAAx] qadd (qmul (evaluate (sepP D) z) (evaluate F z))
      (qmul (evaluate (rightWitness H D) z) (derivative F z)) ≐ qone :=
    bezout_at_point z (bezout_of_zero_remainder F m D hm hF (monic_list_lead _ _) hk)
  have hv : Γ ⊢[PRAAx] evaluate H z ≐ evaluate (phi (succ D)) z := positive_value D hk he hDs z
  have sv : Γ ⊢[PRAAx] evaluate (sepPhi D) z ≐ qmul r (qmul z (derivative F z)) :=
    (evaluation_linearity _ _ z).eqTrans (qmul_congr (.eqRefl _) (euler_evaluation F m z hF))
  have re : Γ ⊢[PRAAx] qmul (qmul r (qmul (evaluate H z) z)) (derivative F z) ≐
      qmul (qmul r (qmul z (derivative F z))) (evaluate H z) :=
    (qmul_associative _ _ _).eqTrans ((qmul_congr (.eqRefl _) (qmul_associative _ _ _)).eqTrans
      ((mul_left_comm _ _ _).eqTrans (qmul_commutative _ _)))
  have x : Γ ⊢[PRAAx] qmul (evaluate (sepPhi D) z) (evaluate (phi (succ D)) z) ≐
      qmul (evaluate (rightWitness H D) z) (derivative F z) :=
    (qmul_congr sv hv.eqSymm).eqTrans (re.eqSymm.eqTrans
      (qmul_congr (right_witness_evaluation H D z).eqSymm (.eqRefl _)))
  exact (qadd_commutative _ _).eqTrans ((qadd_congr (.eqRefl _) x).eqTrans bz)

/-- **`Φ_d` is coprime to `X^g − 1`** for a proper divisor `g = G+1` of `d = D+1`. -/
theorem coprime_binomial (D G z : PTm n) (hExact : Γ ⊢[PRAAx] cyclotomicExact (succ D))
    (hlt : Γ ⊢[PRAAx] lt (succ G) (succ D)) (hdiv : Γ ⊢[PRAAx] rem (succ D) (succ G) ≐ zero) :
    Γ ⊢[PRAAx] qadd (qmul (evaluate (sepPhi D) z) (evaluate (phi (succ D)) z))
      (qmul (evaluate (coB D G) z) (evaluate (binomial (succ G)) z)) ≐ qone := by
  have h2 : Γ ⊢[PRAAx] le two (succ D) :=
    le_trans (Common.succ_le_succ (Common.succ_le_succ (zero_le G))) hlt
  have pd := divisor_binomial D G z (exact_mono (succ D) D hExact (le_succ_self _)) hlt hdiv
  have b : Γ ⊢[PRAAx] qmul (evaluate (coB D G) z) (evaluate (binomial (succ G)) z) ≐
      qmul (evaluate (sepP D) z) (evaluate (divisorMonic D) z) :=
    (qmul_congr (mul_value _ _ z) (.eqRefl _)).eqTrans ((qmul_associative _ _ _).eqTrans
      (qmul_congr (.eqRefl _) ((qmul_commutative _ _).eqTrans pd.eqSymm)))
  exact (qadd_congr (.eqRefl _) b).eqTrans (separable D z hExact h2)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CoprimeStagesSeparable
