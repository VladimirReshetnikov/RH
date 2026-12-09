import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CoprimeStagesSeparable

/-!
# Pairwise coprimality: `Φ_d` and `Φ_j` for `1 ≤ j < d`

Notation: `d = D+1`, `j = J+1` with `j < d`, `Φ_e = phi e`, `[A](z)` the value of a Gaussian list
at `z`, `g = gcd(d, j)`, and `u`, `v` the natural Bezout coefficients of `Core/Bezout`
(`g + v·j = u·d` or `g + u·d = v·j`). `spread a c = 1 + X^a + … + X^((c−1)a)`.

The explicit lists: with `a₁ = sepPhi D`, `b₁ = coB D (g−1)` (so `a₁·Φ_d + b₁·(X^g − 1) = 1`,
`CoprimeStagesSeparable.coprime_binomial`), `X = gauss d d · spread d u` and `w = spread j v`,

* in the first case `α = a₁ + b₁·X`, `β = −b₁·X^g·w`; in the second `α = a₁ − b₁·X^g·X`,
  `β = b₁·w`; the case is selected by the sign of `|g + v·j − u·d|` (`caseGap`);
* `pairA D J = α`, `pairB D J = β·gauss j j`.

Proved, for arbitrary terms:

* `binomial_coprime`: **from `cyclotomicExact d` and `1 ≤ j < d`, `α·Φ_d + β·(X^j − 1) = 1` at
  every point** (`X^g − 1 = Φ_d·X + (X^j − 1)·(−X^g·w)`, or the symmetric identity, from
  `Φ_d·gauss d d = X^d − 1` and `CoprimeStagesSpread`, then `CoprimeStagesLists.bezout_transfer`);
* `pair_bezout`: **`pairA·Φ_d + pairB·Φ_j = 1` at every point** (`X^j − 1 = Φ_j·gauss j j`).

Nothing is assumed beyond the displayed hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CoprimeStagesPairwise

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qmul evaluate)
open GaussianRationalSyntheticDivision (qone qadd_congr qmul_congr qsub_congr)
open GaussianRationalMetric (qsub qnegative)
open GaussianRationalMonicReduction (evaluate_congr)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (power)
open CyclotomicExactDivides (cyclotomicExact)
open CyclotomicFactorPrimeExact (monomial_value binomial_value)
open CoprimeStagesLists (mul plus mul_value plus_value neg_value bezout_transfer subst_mul subst_plus subst_neg)
open CoprimeStagesSpread (spread spread_factor binomial_case_one binomial_case_two power_exponent subst_spread)
open CoprimeStagesProducts (phi gauss binomial_split exact_mono subst_phi subst_gauss)
open CoprimeStagesSeparable (sepPhi coB coprime_binomial subst_sepPhi subst_coB)

local notation "binomial" => GaussianRationalPowerMinusOne.polynomial
local notation "monomial" => GaussianRationalPowerMinusOne.monomial

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The lists -/

/-- `g = gcd(d, j)`. -/
def gcdOf (D J : PTm n) : PTm n := gcd (succ D) (succ J)
/-- The Bezout coefficient of `d`. -/
def coefU (D J : PTm n) : PTm n := Bezout.cur one zero (succ (succ J)) (succ D) (succ J)
/-- The Bezout coefficient of `j`. -/
def coefV (D J : PTm n) : PTm n := Bezout.cur zero one (succ (succ J)) (succ D) (succ J)

@[simp] theorem subst_gcdOf {m : ℕ} (σ : Fin n → PTm m) (D J : PTm n) :
    Syn.subst σ (gcdOf D J) = gcdOf (Syn.subst σ D) (Syn.subst σ J) := by
  show Syn.subst σ (ex (succ (succ J)) ![succ D, succ J]) = _
  rw [subst_ex2]
  simp only [ConciseIPRA.PTm.subst_succ]
  rfl

@[simp] theorem subst_coefU {m : ℕ} (σ : Fin n → PTm m) (D J : PTm n) :
    Syn.subst σ (coefU D J) = coefU (Syn.subst σ D) (Syn.subst σ J) := by
  unfold coefU
  rw [Bezout.subst_cur]
  simp only [ConciseIPRA.PTm.subst_succ]

@[simp] theorem subst_coefV {m : ℕ} (σ : Fin n → PTm m) (D J : PTm n) :
    Syn.subst σ (coefV D J) = coefV (Syn.subst σ D) (Syn.subst σ J) := by
  unfold coefV
  rw [Bezout.subst_cur]
  simp only [ConciseIPRA.PTm.subst_succ]

/-- `gauss d d · spread d u`, with `Φ_d·X = X^(u·d) − 1`. -/
def bigX (D J : PTm n) : PTm n := mul (gauss (succ D) (succ D)) (spread (succ D) (coefU D J))
/-- `spread j v`, with `(X^j − 1)·w = X^(v·j) − 1`. -/
def smallW (D J : PTm n) : PTm n := spread (succ J) (coefV D J)
/-- The coefficient of `X^g − 1`. -/
def coefB (D J : PTm n) : PTm n := coB D (pred (gcdOf D J))

ipra_subst bigX [subst_coefU]
ipra_subst smallW [subst_coefV]
ipra_subst coefB [subst_gcdOf]

def alphaOne (D J : PTm n) : PTm n := plus (sepPhi D) (mul (coefB D J) (bigX D J))
def betaOne (D J : PTm n) : PTm n := mul (coefB D J) (CoprimeStagesLists.neg (mul (monomial (gcdOf D J)) (smallW D J)))
def alphaTwo (D J : PTm n) : PTm n :=
  plus (sepPhi D) (mul (coefB D J) (CoprimeStagesLists.neg (mul (monomial (gcdOf D J)) (bigX D J))))
def betaTwo (D J : PTm n) : PTm n := mul (coefB D J) (smallW D J)

ipra_subst alphaOne
ipra_subst betaOne [GaussianRationalPowerMinusOne.subst_monomial, subst_gcdOf, CoprimeStagesLists.subst_neg]
ipra_subst alphaTwo [GaussianRationalPowerMinusOne.subst_monomial, subst_gcdOf, CoprimeStagesLists.subst_neg]
ipra_subst betaTwo

/-- `|g + v·j − u·d|`: zero exactly in the first Bezout case. -/
def caseGap (D J : PTm n) : PTm n :=
  monus (gcdOf D J + coefV D J * succ J) (coefU D J * succ D) +
    monus (coefU D J * succ D) (gcdOf D J + coefV D J * succ J)

ipra_subst caseGap [subst_gcdOf, subst_coefU, subst_coefV]

/-- The coefficient of `Φ_d`. -/
def pairA (D J : PTm n) : PTm n := RationalArithmetic.select (Signum.sg (caseGap D J)) (alphaOne D J) (alphaTwo D J)
/-- The coefficient of `X^j − 1`. -/
def pairBeta (D J : PTm n) : PTm n := RationalArithmetic.select (Signum.sg (caseGap D J)) (betaOne D J) (betaTwo D J)
/-- The coefficient of `Φ_j`. -/
def pairB (D J : PTm n) : PTm n := mul (pairBeta D J) (gauss (succ J) (succ J))

ipra_subst pairA [Signum.sg]
ipra_subst pairBeta [Signum.sg]
ipra_subst pairB

/-! ### The Bezout identity with `X^j − 1` -/

theorem binomial_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) : Γ ⊢[PRAAx] binomial a ≐ binomial b := by
  ipra_congr (GaussianRationalPowerMinusOne.polynomial (var 0) : PTm 1) with [h]

theorem binomial_coprime (D J z : PTm n) (hExact : Γ ⊢[PRAAx] cyclotomicExact (succ D))
    (hj : Γ ⊢[PRAAx] lt (succ J) (succ D)) :
    Γ ⊢[PRAAx] qadd (qmul (evaluate (pairA D J) z) (evaluate (phi (succ D)) z))
      (qmul (evaluate (pairBeta D J) z) (evaluate (binomial (succ J)) z)) ≐ qone := by
  let d := succ D
  let j := succ J
  let g := gcdOf D J
  let u := coefU D J
  let v := coefV D J
  let f := evaluate (phi d) z
  let X := evaluate (bigX D J) z
  let H := evaluate (binomial j) z
  let w := evaluate (smallW D J) z
  let a := evaluate (sepPhi D) z
  let b := evaluate (coefB D J) z
  let pg := power z g
  have hd : Γ ⊢[PRAAx] d ≐ succ (pred d) := congrSucc (pred_succ D).eqSymm
  have hg : Γ ⊢[PRAAx] g ≐ succ (pred g) := Foundations.ChineseRemainder.gcd_pos hd
  have hdv := gcd_dvd_at hg
  have hgd : Γ ⊢[PRAAx] rem d (succ (pred g)) ≐ zero :=
    (congrAp2 remF (.eqRefl d) hg.eqSymm).eqTrans hdv.andE₁
  have hgj : Γ ⊢[PRAAx] le (succ (pred g)) j :=
    dvd_le ((congrAp2 remF (.eqRefl j) hg.eqSymm).eqTrans hdv.andE₂) (congrSucc (pred_succ J).eqSymm)
  have hlt : Γ ⊢[PRAAx] lt (succ (pred g)) d := le_trans (Common.succ_le_succ hgj) hj
  -- `a·Φ_d + b·(X^g − 1) = 1`
  have h1 : Γ ⊢[PRAAx] qadd (qmul a f) (qmul b (evaluate (binomial g) z)) ≐ qone :=
    (qadd_congr (.eqRefl _) (qmul_congr (.eqRefl _)
      (evaluate_congr (binomial_congr hg) (.eqRefl z)))).eqTrans (coprime_binomial D (pred g) z hExact hlt hgd)
  have hG : Γ ⊢[PRAAx] evaluate (binomial g) z ≐ qsub pg qone := binomial_value g z
  -- `Φ_d·X = z^(u·d) − 1` and `(X^j − 1)·w = z^(v·j) − 1`
  have hFx : Γ ⊢[PRAAx] qmul f X ≐ qsub (power z (u*d)) qone := by
    have s := spread_factor (Γ := Γ) d u z
    have bs := binomial_split (Γ := Γ) D z hExact
    refine (qmul_congr (.eqRefl _) (mul_value _ _ z)).eqTrans ((qmul_associative _ _ _).eqSymm.eqTrans
      ((qmul_congr bs.eqSymm (.eqRefl _)).eqTrans (s.eqTrans ((binomial_value _ z).eqTrans ?_))))
    exact qsub_congr (power_exponent z (mul_comm d u)) (.eqRefl _)
  have hHw : Γ ⊢[PRAAx] qmul H w ≐ qsub (power z (v*j)) qone :=
    (spread_factor j v z).eqTrans ((binomial_value _ z).eqTrans
      (qsub_congr (power_exponent z (mul_comm j v)) (.eqRefl _)))
  have vMonoW : Γ ⊢[PRAAx] evaluate (CoprimeStagesLists.neg (mul (monomial g) (smallW D J))) z ≐
      qnegative (qmul pg w) :=
    (neg_value _ z).eqTrans (GaussianInverseBinomialRows.negative_congr
      ((mul_value _ _ z).eqTrans (qmul_congr (monomial_value g z) (.eqRefl _))))
  have vMonoX : Γ ⊢[PRAAx] evaluate (CoprimeStagesLists.neg (mul (monomial g) (bigX D J))) z ≐
      qnegative (qmul pg X) :=
    (neg_value _ z).eqTrans (GaussianInverseBinomialRows.negative_congr
      ((mul_value _ _ z).eqTrans (qmul_congr (monomial_value g z) (.eqRefl _))))
  ipra_cases zero_or_succ (caseGap D J) as [h0, hpos] with [h1, hG, hFx, hHw, vMonoW, vMonoX]
  · -- the first Bezout case
    have lxy := (monus_zero _).eqSymm.eqTrans (le_congr (.eqRefl _) h0 (le_add_right (monus (g + v*j) (u*d)) _))
    have lyx := (monus_zero _).eqSymm.eqTrans
      (le_congr (.eqRefl _) h0 (le_add_left (monus (u*d) (g + v*j)) (monus (g + v*j) (u*d))))
    have h2 := hG.eqTrans (binomial_case_one g u v d j z f X H w (le_antisymm lxy lyx) hFx hHw)
    have bit := (Common.congrSg h0).eqTrans Signum.sg_zero
    have vA : _ ⊢[PRAAx] evaluate (pairA D J) z ≐ qadd a (qmul b X) :=
      (evaluate_congr (RationalArithmetic.select_zero _ _ _ bit) (.eqRefl z)).eqTrans
        ((plus_value _ _ z).eqTrans (qadd_congr (.eqRefl _) (mul_value _ _ z)))
    have vB : _ ⊢[PRAAx] evaluate (pairBeta D J) z ≐ qmul b (qnegative (qmul pg w)) :=
      (evaluate_congr (RationalArithmetic.select_zero _ _ _ bit) (.eqRefl z)).eqTrans
        ((mul_value _ _ z).eqTrans (qmul_congr (.eqRefl _) vMonoW))
    exact (qadd_congr (qmul_congr vA (.eqRefl _)) (qmul_congr vB (.eqRefl _))).eqTrans (bezout_transfer h1 h2)
  · -- the second Bezout case
    have bit := (Common.congrSg hpos).eqTrans (Signum.sg_succ _)
    have vA : _ ⊢[PRAAx] evaluate (pairA D J) z ≐ qadd a (qmul b (qnegative (qmul pg X))) :=
      (evaluate_congr (RationalArithmetic.select_one _ _ _ bit) (.eqRefl z)).eqTrans
        ((plus_value _ _ z).eqTrans (qadd_congr (.eqRefl _) ((mul_value _ _ z).eqTrans
          (qmul_congr (.eqRefl _) vMonoX))))
    have vB : _ ⊢[PRAAx] evaluate (pairBeta D J) z ≐ qmul b w :=
      (evaluate_congr (RationalArithmetic.select_one _ _ _ bit) (.eqRefl z)).eqTrans (mul_value _ _ z)
    ipra_cases bezout_at d j as [heq1, heq2] with [hpos, h1, hG, hFx, hHw, vA, vB]
    · -- the first equation contradicts a positive gap
      have e := (congrAdd ((congrMonus heq1 (.eqRefl _)).eqTrans (monus_self _))
        ((congrMonus (.eqRefl _) heq1).eqTrans (monus_self _))).eqTrans (add_zero _)
      exact lt_zero_absurd (i := pred (caseGap D J)) _ ((monus_zero _).eqTrans (hpos.eqSymm.eqTrans e))
    · have h2 := hG.eqTrans (binomial_case_two g u v d j z f X H w heq2 hFx hHw)
      exact (qadd_congr (qmul_congr vA (.eqRefl _)) (qmul_congr vB (.eqRefl _))).eqTrans (bezout_transfer h1 h2)

/-- **Pairwise coprimality**: `pairA·Φ_d + pairB·Φ_j = 1` at every point, for `1 ≤ j < d`. -/
theorem pair_bezout (D J z : PTm n) (hExact : Γ ⊢[PRAAx] cyclotomicExact (succ D))
    (hj : Γ ⊢[PRAAx] lt (succ J) (succ D)) :
    Γ ⊢[PRAAx] qadd (qmul (evaluate (pairA D J) z) (evaluate (phi (succ D)) z))
      (qmul (evaluate (pairB D J) z) (evaluate (phi (succ J)) z)) ≐ qone := by
  have bs := binomial_split J z (exact_mono (succ D) (succ J) hExact (le_trans (le_succ_self _) hj))
  exact (qadd_congr (.eqRefl _) ((qmul_congr (mul_value _ _ z) (.eqRefl _)).eqTrans
    ((CoprimeStagesLists.mul_assoc_swap _ _ _).eqTrans (qmul_congr (.eqRefl _) bs.eqSymm)))).eqTrans
    (binomial_coprime D J z hExact hj)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CoprimeStagesPairwise
