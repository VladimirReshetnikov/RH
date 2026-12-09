import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CoprimeStagesLists

/-!
# Spread geometric lists and the binomial Bezout identities

Notation as in `CoprimeStagesLists`; `[A](z)` is the value of a Gaussian list `A` at `z`, and
`binomial a` is the list of `X^a − 1`.

* `spread a c` is the list of `1 + X^a + X^(2a) + … + X^((c−1)a)`, computed by the recursion
  `spread a 0 = 0`, `spread a (c+1) = X^a·spread a c + 1` (with `mul`, `plus`).

Proved, for arbitrary terms:

* `spread_factor`: `(X^a − 1)·spread a c = X^(a·c) − 1` at every point (induction on `c`);
* `binomial_case_one`: if `g + v·j = u·d` and at a point `[F](z)·[x](z) = z^(u·d) − 1`,
  `[H](z)·[w](z) = z^(v·j) − 1`, then `z^g − 1 = [F](z)·[x](z) + [H](z)·(−z^g·[w](z))`;
* `binomial_case_two`: the same with the roles exchanged, for `g + u·d = v·j`:
  `z^g − 1 = [F](z)·(−z^g·[x](z)) + [H](z)·[w](z)`.

Nothing is assumed beyond the displayed hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CoprimeStagesSpread

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero qadd qmul evaluate canonical qadd_canonical qmul_canonical)
open GaussianRationalSyntheticDivision (qone qadd_congr qmul_congr qsub_congr qone_canonical)
open GaussianRationalMetric (qsub qnegative)
open GaussianRationalReciprocal (power power_zero power_succ power_canonical)
open GaussianRationalPowerAlgebra (qmul_commutative power_add)
open CoprimeStagesLists (mul plus unit nil mul_value plus_value unit_value nil_value mul_negative
  geometric_step peel_identity subst_mul subst_plus subst_unit subst_nil)
open CyclotomicFactorPrimeExact (monomial_value binomial_value)

local notation "binomial" => GaussianRationalPowerMinusOne.polynomial
local notation "monomial" => GaussianRationalPowerMinusOne.monomial

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem power_exponent (z : PTm n) {k k' : PTm n} (h : Γ ⊢[PRAAx] k ≐ k') :
    Γ ⊢[PRAAx] power z k ≐ power z k' :=
  congrAp2 GaussianRationalReciprocal.powerF h (.eqRefl z)

/-! ### The spread geometric list -/

def spreadStep (a S : PTm n) : PTm n := plus (mul (monomial a) S) unit

ipra_subst spreadStep [GaussianRationalPowerMinusOne.subst_monomial]

def spreadStepF : PR 2 := PTm.toPR (spreadStep (var 0) (var 1))
def spreadInitial : PTm 1 := nil
def spreadBody : PTm 3 := app spreadStepF ![var 2, var 1]
def spreadF : PR 2 := rec2 spreadInitial spreadBody

/-- `1 + X^a + … + X^((c−1)a)`. -/
def spread (a c : PTm n) : PTm n := ap2 spreadF c a

ipra_subst spread

theorem spread_zero (a : PTm n) : Γ ⊢[PRAAx] spread a zero ≐ nil := by
  have e := rec2_zero (Γ := Γ) spreadInitial spreadBody a
  simp only [spreadInitial, subst_nil] at e
  exact e

theorem step_program (a S : PTm n) : Γ ⊢[PRAAx] app spreadStepF ![a, S] ≐ spreadStep a S := by
  simpa [spreadStepF] using toPR_eq (Γ := Γ) (spreadStep (var 0) (var 1) : PTm 2) ![a, S]

theorem spread_succ (a c : PTm n) : Γ ⊢[PRAAx] spread a (succ c) ≐ spreadStep a (spread a c) := by
  have e : Γ ⊢[PRAAx] spread a (succ c) ≐ app spreadStepF ![a, spread a c] :=
    rec2_succ_app spreadInitial spreadStepF ![var 2, var 1] c a _
      (by funext i; fin_cases i <;> simp <;> rfl)
  exact e.eqTrans (step_program _ _)

/-- The factorization law at step `c`. -/
def spreadLaw (a z c : PTm n) : Fm PTm n :=
  qmul (qsub (power z a) qone) (evaluate (spread a c) z) ≐ qsub (power z (a*c)) qone

ipra_subst spreadLaw [GaussianRationalHorner.subst_qmul, GaussianRationalMetric.subst_qsub,
  GaussianRationalReciprocal.subst_power, GaussianRationalHorner.subst_evaluate,
  GaussianRationalSyntheticDivision.subst_qone]

theorem spread_base (a z : PTm n) : Γ ⊢[PRAAx] spreadLaw a z zero := by
  unfold spreadLaw
  have v : Γ ⊢[PRAAx] evaluate (spread a zero) z ≐ qzero :=
    (GaussianRationalMonicReduction.evaluate_congr (spread_zero a) (.eqRefl z)).eqTrans (nil_value z)
  have r : Γ ⊢[PRAAx] qsub (power z (a*zero)) qone ≐ qzero :=
    (qsub_congr ((power_exponent z (mul_zero a)).eqTrans (power_zero z))
      (.eqRefl _)).eqTrans (GaussianCoefficientNormOrder.qsub_self _)
  exact (qmul_congr (.eqRefl _) v).eqTrans
    ((GaussianRationalSyntheticDivision.qmul_zero_right _).eqTrans r.eqSymm)

theorem spread_step (a z c : PTm n) (ih : Γ ⊢[PRAAx] spreadLaw a z c) : Γ ⊢[PRAAx] spreadLaw a z (succ c) := by
  unfold spreadLaw at ih ⊢
  let p := power z a
  let S := evaluate (spread a c) z
  have v : Γ ⊢[PRAAx] evaluate (spread a (succ c)) z ≐ qadd (qmul p S) qone :=
    (GaussianRationalMonicReduction.evaluate_congr (spread_succ a c) (.eqRefl z)).eqTrans
      ((plus_value _ _ z).eqTrans (qadd_congr ((mul_value _ _ z).eqTrans
        (qmul_congr (monomial_value a z) (.eqRefl _))) (unit_value z)))
  have g := geometric_step p (power z (a*c)) S (power_canonical _ _) ih
  have e : Γ ⊢[PRAAx] qmul p (power z (a*c)) ≐ power z (a * succ c) :=
    (qmul_commutative _ _).eqTrans ((power_add z (a*c) a).eqSymm.eqTrans
      (power_exponent z (mul_succ a c).eqSymm))
  exact (qmul_congr (.eqRefl _) v).eqTrans (g.eqTrans (qsub_congr e (.eqRefl _)))

theorem spread_law (a z c : PTm n) : Γ ⊢[PRAAx] spreadLaw a z c := by
  have all : Γ ⊢[PRAAx] .all (spreadLaw (Syn.shift a) (Syn.shift z) (var 0)) := by
    ipra_qfind (trivial) [subst_spreadLaw]
    · exact spread_base a z
    · exact spread_step (Γ := spreadLaw (Syn.shift a) (Syn.shift z) (var 0) :: Γ.map Fm.shift)
        (Syn.shift a) (Syn.shift z) (var 0) Prf.hyp0
  ipra_simpa_inst [subst_spreadLaw] using all.allE c

/-- **The spread factorization**: `(X^a − 1)·(1 + X^a + … + X^((c−1)a)) = X^(a·c) − 1`. -/
theorem spread_factor (a c z : PTm n) :
    Γ ⊢[PRAAx] qmul (evaluate (binomial a) z) (evaluate (spread a c) z) ≐ evaluate (binomial (a*c)) z :=
  (qmul_congr (binomial_value a z) (.eqRefl _)).eqTrans ((spread_law a z c).eqTrans (binomial_value _ z).eqSymm)

/-! ### The two binomial identities -/

/-- `g + v·j = u·d`: `z^g − 1 = F·x + H·(−z^g·w)` from `F·x = z^(u·d) − 1`, `H·w = z^(v·j) − 1`. -/
theorem binomial_case_one (g u v d j z F x H w : PTm n) (hB : Γ ⊢[PRAAx] g + v*j ≐ u*d)
    (hFx : Γ ⊢[PRAAx] qmul F x ≐ qsub (power z (u*d)) qone)
    (hHw : Γ ⊢[PRAAx] qmul H w ≐ qsub (power z (v*j)) qone) :
    Γ ⊢[PRAAx] qsub (power z g) qone ≐ qadd (qmul F x) (qmul H (qnegative (qmul (power z g) w))) := by
  have top : Γ ⊢[PRAAx] power z (u*d) ≐ qmul (power z g) (power z (v*j)) :=
    (power_exponent z hB.eqSymm).eqTrans (power_add z g (v*j))
  have second : Γ ⊢[PRAAx] qmul H (qnegative (qmul (power z g) w)) ≐
      qnegative (qmul (power z g) (qsub (power z (v*j)) qone)) :=
    (mul_negative _ _).eqTrans (GaussianInverseBinomialRows.negative_congr
      ((CoprimeStagesLists.mul_left_comm _ _ _).eqTrans (qmul_congr (.eqRefl _) hHw)))
  exact (peel_identity (power z g) (power z (v*j)) (power_canonical _ _)).eqSymm.eqTrans
    (qadd_congr (hFx.eqTrans (qsub_congr top (.eqRefl _))).eqSymm second.eqSymm)

/-- `g + u·d = v·j`: `z^g − 1 = F·(−z^g·x) + H·w` from `F·x = z^(u·d) − 1`, `H·w = z^(v·j) − 1`. -/
theorem binomial_case_two (g u v d j z F x H w : PTm n) (hB : Γ ⊢[PRAAx] g + u*d ≐ v*j)
    (hFx : Γ ⊢[PRAAx] qmul F x ≐ qsub (power z (u*d)) qone)
    (hHw : Γ ⊢[PRAAx] qmul H w ≐ qsub (power z (v*j)) qone) :
    Γ ⊢[PRAAx] qsub (power z g) qone ≐ qadd (qmul F (qnegative (qmul (power z g) x))) (qmul H w) :=
  (binomial_case_one g v u j d z H w F x hB hHw hFx).eqTrans (GaussianReciprocalHorner.qadd_commutative _ _)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CoprimeStagesSpread
