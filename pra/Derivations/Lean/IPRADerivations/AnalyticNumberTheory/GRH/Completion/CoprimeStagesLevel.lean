import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CoprimeStagesFold
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicCompositeLevel

/-!
# The coprimality step, and the cyclotomic level with no further hypothesis

Notation as in `CyclotomicCompositeStage`: `m = k+1`, `S_d = stage k d = ∏_{e ∣ m, e < d} Φ_e`
(rational lists), `dividesBinomial S k` (`S ∣ X^m − 1`), `phiDivides S Φ_d k`
(`Φ_d ∣ (X^m − 1)/S`, the division of the computed cofactor by `Φ_d` is exact), and
`coprimeStages = ∀k ∀d stageCoprime k d`. Gaussian lists and values `[A](z)` as in
`CoprimeStagesLists`.

For `d = D+1 ≤ k` with `d ∣ m` let `C = (X^m − 1)/S_d` be the computed cofactor and
`(U, V) = bez k D d` the Bezout lists of `CoprimeStagesFold`. The explicit quotient is

  `Q = C·U + V·(gauss d d · spread d (m/d))`,

the second factor being `(X^m − 1)/Φ_d = P_d·(1 + X^d + … + X^(m−d))`.

Proved, for arbitrary terms:

* `cofactor_point`: if every division below `m` is exact, `d < m`, `d ∣ m` and `S_d ∣ X^m − 1`, then
  `C = Φ_d·Q` at every point (`U·Φ_d + V·S_d = 1`, `S_d·C = X^m − 1 = Φ_d·P_d·spread`,
  `CoprimeStagesLists.bezout_cofactor`);
* `phi_divides_at`: hence `phiDivides S_d Φ_d k` (`CoprimeStagesLists.zero_remainder_of_factor`);
* `coprime_stages`: **`coprimeStages`, with no hypothesis** (in every context);
* `exact_at`: **`exactAt k` for every `k`**: `∏_{d ∣ m, d < m} Φ_d` divides `X^m − 1` for every `m ≥ 1`;
* `selected_level_at_cyclotomic`: **the final principal level at the discriminant of the computed
  `Φ_(q₁)`** (`CyclotomicCompositeLevel.selected_level_at_cyclotomic` without `hCop`).

Hypotheses that remain in `selected_level_at_cyclotomic`: only the public guards of
`selected_level_at_pi_bracket` (`source` twice, `18480 ∣ q`, `q ∣ 2·(d+1)`, the cutoff floor and the
grid index `later`). No cyclotomic hypothesis remains.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CoprimeStagesLevel

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qmul evaluate)
open GaussianRationalSyntheticDivision (qone qadd_congr qmul_congr)
open GaussianRationalMonicReduction (evaluate_congr)
open GaussianReciprocalHorner (qmul_associative)
open GaussianPowerFactorMonicQuotient (cofactor cofactor_length power_product_evaluation)
open CyclotomicRowsConstantBridge (monic_list_length monic_list_lead)
open CyclotomicProgramTable (cyclotomicList)
open CyclotomicExactDivides (exactAt cyclotomicExact)
open CyclotomicCompositeValues (degreeOf monicOf phi_degree_positive)
open CyclotomicCompositeDivides (dividesBinomial phiDivides)
open CyclotomicCompositeStage (stage stageCoprime coprimeStages subst_stage)
open CoprimeStagesLists (mul plus mul_value plus_value value_canonical bezout_cofactor zero_remainder_of_factor
  subst_mul subst_plus)
open CoprimeStagesSpread (spread spread_factor subst_spread)
open CoprimeStagesProducts (phi gauss stage_value binomial_split exact_mono subst_phi subst_gauss)
open CoprimeStagesPairwise (binomial_congr)
open CoprimeStagesFold (bez bez_law subst_bez)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)

local notation "binomial" => GaussianRationalPowerMinusOne.polynomial

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The cofactor and its quotient -/

/-- `C = (X^m − 1)/S_d`, the computed cofactor, `d = D+1`. -/
def cofactorOf (k D : PTm n) : PTm n :=
  cofactor (monicOf (stage k (succ D))) (degreeOf (stage k (succ D))) k

/-- `(X^m − 1)/Φ_d = P_d·(1 + X^d + … + X^(m−d))`. -/
def binomialQuotient (k D : PTm n) : PTm n :=
  mul (gauss (succ D) (succ D)) (spread (succ D) (quo (succ k) (succ D)))

/-- `Q = C·U + V·((X^m − 1)/Φ_d)`. -/
def cofactorQuotient (k D : PTm n) : PTm n :=
  plus (mul (cofactorOf k D) (fstT (bez k D (succ D))))
    (mul (sndT (bez k D (succ D))) (binomialQuotient k D))

ipra_subst cofactorOf
ipra_subst binomialQuotient
ipra_subst cofactorQuotient

/-- **`C = Φ_d·Q` at a point.** -/
theorem cofactor_point (k D z : PTm n) (hExact : Γ ⊢[PRAAx] cyclotomicExact k)
    (hlt : Γ ⊢[PRAAx] lt (succ D) (succ k)) (hdiv : Γ ⊢[PRAAx] rem (succ k) (succ D) ≐ zero)
    (hDS : Γ ⊢[PRAAx] dividesBinomial (stage k (succ D)) k) :
    Γ ⊢[PRAAx] evaluate (cofactorOf k D) z ≐
      qmul (evaluate (phi (succ D)) z) (evaluate (cofactorQuotient k D) z) := by
  let d := succ D
  let m := succ k
  let S := stage k d
  let Sg := monicOf S
  let e := degreeOf S
  let Cof := cofactorOf k D
  let U := fstT (bez k D d)
  let V := sndT (bez k D d)
  let H := binomialQuotient k D
  let f := evaluate (phi d) z
  have hdk : Γ ⊢[PRAAx] le d k := (succ_monus_succ _ _).eqSymm.eqTrans hlt
  have hdm : Γ ⊢[PRAAx] le d m := le_trans hdk (le_succ_self _)
  have hExactD : Γ ⊢[PRAAx] cyclotomicExact d := exact_mono k d hExact hdk
  -- `S_d·C = X^m − 1`
  have p1 := power_product_evaluation Sg e k z hDS.andE₁ (monic_list_length _ _) (monic_list_lead _ _) hDS.andE₂
  have p2 := GaussianRationalPolynomialProduct.product_evaluation (Γ := Γ) Sg Cof e (succ (succ k)) z
    (monic_list_length _ _) (cofactor_length _ _ _)
  have sc : Γ ⊢[PRAAx] qmul (evaluate Sg z) (evaluate Cof z) ≐ evaluate (binomial m) z := p2.eqSymm.eqTrans p1
  -- `U·Φ_d + V·S_d = 1`
  have bl : Γ ⊢[PRAAx] qadd (qmul (evaluate U z) f) (qmul (evaluate V z) (evaluate (gauss m d) z)) ≐ qone :=
    Prf.impE (bez_law k D z d hExactD) (le_refl _)
  have sv : Γ ⊢[PRAAx] evaluate Sg z ≐ evaluate (gauss m d) z := stage_value k z d hExact hdm
  have h1 : Γ ⊢[PRAAx] qadd (qmul (evaluate U z) f) (qmul (evaluate V z) (evaluate Sg z)) ≐ qone :=
    (qadd_congr (.eqRefl _) (qmul_congr (.eqRefl _) sv)).eqTrans bl
  -- `X^m − 1 = Φ_d·H`
  have hm : Γ ⊢[PRAAx] m ≐ d * quo m d := eq_of_dvd hdiv
  have bH : Γ ⊢[PRAAx] evaluate (binomial m) z ≐ qmul f (evaluate H z) :=
    (evaluate_congr (binomial_congr hm) (.eqRefl z)).eqTrans ((spread_factor d (quo m d) z).eqSymm.eqTrans
      ((qmul_congr (binomial_split D z hExactD) (.eqRefl _)).eqTrans ((qmul_associative _ _ _).eqTrans
        (qmul_congr (.eqRefl _) (mul_value _ _ z).eqSymm))))
  have cof := bezout_cofactor h1 (sc.eqTrans bH) (value_canonical Cof z)
  have vQ : Γ ⊢[PRAAx] evaluate (cofactorQuotient k D) z ≐
      qadd (qmul (evaluate Cof z) (evaluate U z)) (qmul (evaluate V z) (evaluate H z)) :=
    (plus_value _ _ z).eqTrans (qadd_congr (mul_value _ _ z) (mul_value _ _ z))
  exact cof.eqTrans (qmul_congr (.eqRefl _) vQ.eqSymm)

theorem cofactor_factor (k D : PTm n) (hExact : Γ ⊢[PRAAx] cyclotomicExact k)
    (hlt : Γ ⊢[PRAAx] lt (succ D) (succ k)) (hdiv : Γ ⊢[PRAAx] rem (succ k) (succ D) ≐ zero)
    (hDS : Γ ⊢[PRAAx] dividesBinomial (stage k (succ D)) k) :
    Γ ⊢[PRAAx] .all (evaluate (Syn.shift (cofactorOf k D)) (var 0) ≐
      qmul (evaluate (Syn.shift (phi (succ D))) (var 0)) (evaluate (Syn.shift (cofactorQuotient k D)) (var 0))) := by
  ipra_enter with [hExact, hlt, hdiv, hDS]
    using [subst_cofactorOf, subst_cofactorQuotient, subst_phi, CyclotomicExactDivides.subst_cyclotomicExact,
      CyclotomicCompositeDivides.subst_dividesBinomial, subst_stage]
  exact cofactor_point (Syn.shift k) (Syn.shift D) (var 0) hExact hlt hdiv hDS

theorem length_positive_of_plus (A B : PTm n) (hA : Γ ⊢[PRAAx] le one (length A)) :
    Γ ⊢[PRAAx] length (plus A B) ≐ succ (pred (length (plus A B))) :=
  Common.pos_of_one_le (le_congr (.eqRefl _) (GaussianRationalPolynomialBuffers.added_length _ _ _).eqSymm
    (le_trans hA (le_add_right _ _)))

/-- **`Φ_d ∣ (X^m − 1)/S_d`.** -/
theorem phi_divides_at (k D : PTm n) (hExact : Γ ⊢[PRAAx] cyclotomicExact k)
    (hlt : Γ ⊢[PRAAx] lt (succ D) (succ k)) (hdiv : Γ ⊢[PRAAx] rem (succ k) (succ D) ≐ zero)
    (hDS : Γ ⊢[PRAAx] dividesBinomial (stage k (succ D)) k) :
    Γ ⊢[PRAAx] phiDivides (stage k (succ D)) (cyclotomicList (succ D)) k := by
  let Q := cofactorQuotient k D
  have hA : Γ ⊢[PRAAx] le one (length (mul (cofactorOf k D) (fstT (bez k D (succ D))))) :=
    le_congr (.eqRefl _) (GaussianRationalPolynomialProduct.product_length _ _ _ _).eqSymm
      (Common.succ_le_succ (zero_le _))
  exact zero_remainder_of_factor (phi (succ D)) Q (cofactorOf k D) (degreeOf (cyclotomicList (succ D)))
    (pred (length Q)) (succ (succ k)) (phi_degree_positive (succ D) (zero_lt_succ _))
    (monic_list_length _ _) (monic_list_lead _ _) (length_positive_of_plus _ _ hA) (cofactor_length _ _ _)
    (cofactor_factor k D hExact hlt hdiv hDS)

/-! ### The coprimality step and the level -/

theorem stage_coprime_succ (k D : PTm n) : Γ ⊢[PRAAx] stageCoprime k (succ D) := by
  unfold stageCoprime
  refine .impI (.impI (.impI (.impI (.impI ?_))))
  exact phi_divides_at k D Prf.hyp0.wk.wk.wk.wk Prf.hyp0.wk.wk Prf.hyp0.wk Prf.hyp0

theorem stage_coprime (k d : PTm n) : Γ ⊢[PRAAx] stageCoprime k d := by
  have rule : Γ ⊢[PRAAx] cyclotomicExact k ⟶ le two d ⟶ (lt d (succ k) ⟶ (rem (succ k) d ≐ zero) ⟶
      dividesBinomial (stage k d) k ⟶ phiDivides (stage k d) (cyclotomicList d) k) := by
    refine .impI (.impI ?_)
    let Δ := le two d :: cyclotomicExact k :: Γ
    have hd : Δ ⊢[PRAAx] d ≐ succ (pred d) :=
      Common.pos_of_one_le (le_trans (Common.succ_le_succ (zero_le one)) Prf.hyp0)
    have h := stage_coprime_succ (Γ := Δ) k (pred d)
    have full : Δ ⊢[PRAAx] stageCoprime k d := by
      have out := Prf.eqSubst (Ax := PRAAx) (Γ := Δ) (stageCoprime (var 0) (var 1) : Fm PTm 2)
        ![k, succ (pred d)] ![k, d] (fun i => by fin_cases i; exact .eqRefl _; exact hd.eqSymm)
        (by simpa using h)
      simpa using out
    unfold stageCoprime at full
    exact Prf.impE (Prf.impE full Prf.hyp0.wk) Prf.hyp0
  exact rule

/-- **The coprimality step holds**: `coprimeStages` with no hypothesis. -/
theorem coprime_stages : Γ ⊢[PRAAx] coprimeStages := by
  unfold coprimeStages
  exact .allI (.allI (stage_coprime (var 1) (var 0)))

/-- **Exactness at every `m = k+1`**: `∏_{d ∣ m, d < m} Φ_d` divides `X^m − 1`. -/
theorem exact_at (k : PTm n) : Γ ⊢[PRAAx] exactAt k :=
  CyclotomicCompositeLevel.exact_at k coprime_stages

/-! ### The final level -/

section Level

open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open CyclotomicRowsEulerRows (differentRows)
open CyclotomicProgramTable (cyclotomicRow)
open FinalLevelCofinalPower (integralDenominator integralNumerator piPrecision)
open FinalLevelDifferentNorm (discriminant)
open FinalLevelPlaceCount (fullCount)
open FinalLevelPowerWindow (upper)
open FinalLevelRationalCutoff (roundUp)
open FinalLevelTargetPower (levelPower)
open PrimeRemainderAdmissibleConductor (conductor)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPrincipalLevel (windowWidth)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrincipalLevelModulus (progressionModulus)
open PrincipalLevelPrimeWindowScan (intervalRow selectInterval)
open PrincipalLevelSplitRoot (betaReal betaImag)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)

/-- **The final level at the discriminant of the computed `Φ_(q₁)`**, with only the public guards. -/
theorem selected_level_at_cyclotomic {Θ : List (Fm PTm 1)} (s : Inputs) (x t j : PTm 1)
    (srcF : Θ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Θ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Θ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) x)
    (orig : Θ ⊢[PRAAx] dvd (num 18480) s.leftModulus)
    (twistDivides : Θ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (later : Θ ⊢[PRAAx] le (piPrecision s x) j) :
    let Φ := cyclotomicRow (conductor s.leftModulus x)
    let D := discriminant Φ (differentRows Φ (fullCount s.leftModulus x)) s.twist
      (fullCount s.leftModulus x)
    let k := piPrecision s x
    let U := integralNumerator s x t D (FinalLevelPiBracket.denominator k)
    let V := integralDenominator s x t (FinalLevelPiBracket.numerator k)
    let E := levelPower (fullCount s.leftModulus x)
    let W := windowWidth s x t
    let Q := progressionModulus s.leftModulus s.twist x
    let p := selectInterval Q (roundUp U V E) (upper U V E W)
    let A := integralNumerator s x t D (FinalLevelPiBracket.piDen j)
    let B := integralDenominator s x t (two*FinalLevelPiBracket.piNum j)
    Θ ⊢[PRAAx] intervalRow p Q (roundUp U V E) (upper U V E W) ⋏
      (betaReal p*betaReal p+betaImag p*betaImag p ≐ p) ⋏
      le A (B*pw p E) ⋏ le (B*pw p E) (A*pw (pw two (succ (succ W))) E) :=
  CyclotomicCompositeLevel.selected_level_at_cyclotomic s x t j srcF srcG large orig twistDivides
    coprime_stages later

end Level

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CoprimeStagesLevel
