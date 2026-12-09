import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicCompositeStage

/-!
# Exactness of every cyclotomic division, and the final level at the actual conductor

Notation as in `CyclotomicExactDivides`: `exactAt k` says that the monic division of
`X^(k+1) − 1` by `P_(k+1) = ∏_{d ∣ k+1, d < k+1} Φ_d` (the computed lists) leaves remainder zero,
and `cyclotomicExact N` says `exactAt k` for every `k < N`. `coprimeStages` is the coprimality step
of `CyclotomicCompositeStage`: for every `m = k+1` and every divisor `2 ≤ d < m` of `m`, if all
divisions below `m` are exact and `S_d = ∏_{e ∣ m, e < d} Φ_e` divides `X^m − 1`, then
`Φ_d ∣ (X^m − 1)/S_d`.

Proved, for arbitrary terms:

* `cyclotomic_exact`: **from `coprimeStages`, `cyclotomicExact N` for every `N`** (bounded
  induction on `N`; the step is `CyclotomicCompositeStage.exact_step`);
* `exact_at`: **from `coprimeStages`, `exactAt k` for every `k`**, i.e. `P_m ∣ X^m − 1` for every
  `m ≥ 1`, prime, prime power or composite;
* `selected_level_at_cyclotomic`: the final level at the discriminant of the computed `Φ_(q₁)` of
  `CyclotomicFactorPrimeExact.selected_level_at_exact_conductor`, with `exactAt (q₁ − 1)` replaced
  by `coprimeStages`.

Hypotheses that remain in `selected_level_at_cyclotomic`, besides the public guards of
`selected_level_at_pi_bracket` (`source` twice, `18480 ∣ q`, `q ∣ 2·(d+1)`, the cutoff floor and
the grid index): `hCop : coprimeStages`, the coprimality of each computed `Φ_d` with the product
of the computed `Φ_e`, `e < d`, `e ∣ m`, inside `X^m − 1`, stated as the divisibility
`Φ_d ∣ (X^m − 1)/S_d`. It is not proved here.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicCompositeLevel

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMonicReduction (reducedRemainder)
open CyclotomicRowsEulerRows (differentRows)
open CyclotomicProgramTable (cyclotomicRow)
open CyclotomicExactDivides (exactAt cyclotomicExact divisorMonic divisorDegree exact_at_of)
open CyclotomicFactorPrimeExact (selected_level_at_exact_conductor)
open CyclotomicCompositeStage (coprimeStages exact_step subst_coprimeStages)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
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

local notation "binomial" => GaussianRationalPowerMinusOne.polynomial

section Exactness

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `cyclotomicExact N` as a bounded formula. -/
def exactSyntax (N : PTm n) : BFm n :=
  .all N (.eq (reducedRemainder (divisorMonic (var 0)) (binomial (succ (var 0))) (divisorDegree (var 0))
    (succ (var 0))) (GaussianRationalPolynomialBuffers.zeros (divisorDegree (var 0))))

theorem exact_formula (N : PTm n) : formula (exactSyntax N) = cyclotomicExact N := rfl

theorem exact_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) (ha : Γ ⊢[PRAAx] exactAt a) :
    Γ ⊢[PRAAx] exactAt b := by
  have out := Prf.eqSubst (Ax := PRAAx) (Γ := Γ) (exactAt (var 0) : Fm PTm 1) ![a] ![b]
    (fun i => by fin_cases i; exact h) (by simpa using ha)
  simpa using out

theorem exact_base : Γ ⊢[PRAAx] cyclotomicExact (zero : PTm n) := by
  unfold cyclotomicExact
  ipra_enter [hd]
  exact lt_zero_absurd _ hd

theorem exact_succ (N : PTm n) (hCop : Γ ⊢[PRAAx] coprimeStages) (ih : Γ ⊢[PRAAx] cyclotomicExact N) :
    Γ ⊢[PRAAx] cyclotomicExact (succ N) := by
  have top := exact_step N ih hCop
  unfold cyclotomicExact
  ipra_enter [hd] with [ih, top]
  refine .orE (lt_or_le (var 0) (Syn.shift N)) ?_ ?_
  · exact exact_at_of _ _ ih.wk Prf.hyp0
  · have same := le_antisymm ((succ_monus_succ _ _).eqSymm.eqTrans hd.wk) Prf.hyp0
    exact exact_congr same.eqSymm top.wk

/-- **Every division up to `N` is exact**, from the coprimality step. -/
theorem cyclotomic_exact (N : PTm n) (hCop : Γ ⊢[PRAAx] coprimeStages) :
    Γ ⊢[PRAAx] cyclotomicExact N := by
  have tc : Γ.map Fm.shift ⊢[PRAAx] coprimeStages := by
    simpa only [Fm.shift, subst_coprimeStages] using hCop.shift
  let S := exactSyntax (var 0 : PTm (n+1))
  have all : Γ ⊢[PRAAx] .all (cyclotomicExact (var 0 : PTm (n+1))) := by
    change Γ ⊢[PRAAx] .all (formula S)
    apply Foundations.BoundedSyntaxInduction.induction S
    · simp only [S, exact_formula, CyclotomicExactDivides.subst_cyclotomicExact, Syn.subst_var, Syn.inst_zero]
      exact exact_base
    · simp only [S, exact_formula, CyclotomicExactDivides.subst_cyclotomicExact, Syn.subst_var, Syn.repl_zero]
      exact exact_succ _ tc.wk Prf.hyp0
  simpa only [CyclotomicExactDivides.subst_cyclotomicExact, Syn.subst_var, Syn.inst_zero] using all.allE N

/-- **Exactness at every `m = k+1`**: `∏_{d ∣ m, d < m} Φ_d` divides `X^m − 1`. -/
theorem exact_at (k : PTm n) (hCop : Γ ⊢[PRAAx] coprimeStages) : Γ ⊢[PRAAx] exactAt k :=
  exact_at_of (succ k) k (cyclotomic_exact (succ k) hCop) (le_refl _)

end Exactness

/-! ### The final level -/

variable {Γ : List (Fm PTm 1)}

/-- **The final level at the discriminant of the computed `Φ_(q₁)`**, from the coprimality step. -/
theorem selected_level_at_cyclotomic (s : Inputs) (x t j : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) x)
    (orig : Γ ⊢[PRAAx] dvd (num 18480) s.leftModulus)
    (twistDivides : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hCop : Γ ⊢[PRAAx] coprimeStages)
    (later : Γ ⊢[PRAAx] le (piPrecision s x) j) :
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
    Γ ⊢[PRAAx] intervalRow p Q (roundUp U V E) (upper U V E W) ⋏
      (betaReal p*betaReal p+betaImag p*betaImag p ≐ p) ⋏
      le A (B*pw p E) ⋏ le (B*pw p E) (A*pw (pw two (succ (succ W))) E) :=
  selected_level_at_exact_conductor s x t j srcF srcG large orig twistDivides
    (exact_at _ hCop) later

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicCompositeLevel
