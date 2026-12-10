import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedCharacterPerronTwoCutoff

/-! Pay the centered literal Perron pair at the original harmonic comparator scale. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterPerronAnalyticPayment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open ComparatorHarmonicProgressions (harmonicUnit)
open GaussianRootSchedule (binary_length_minimal)
open GeneratedExponentTables (count)
open OneSidedReportScaleTerms (reportHT reportJT reportLT)
open RetainedCharacterPerronAggregate (principalRowError)
open RetainedCharacterPerronTwoCutoff (literalReportPairRadius)
open RetainedComparatorHarmonicCutoff (rowErrorDenominator)
open RetainedComparatorHarmonicRetiming (comparator_harmonic_geometry)
open RetainedPrincipalFiniteEulerSchedule (sampleClock)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-- The power of the report logarithm and the floor-root factor in the
literal harmonic progression allowance. -/
def reportScale (N : PTm n) : PTm n :=
  let b := succ (blog (two*N))
  succ (isqrt N)*(b*b)

/-- The original report precision fits the comparator logarithmic term. -/
theorem report_log_le (N : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] le (reportLT N) (succ (blog (two*N))) := by
  let X := two*N; let b := succ (blog X)
  have eq : Γ ⊢[PRAAx] succ X ≐ two+monus X one := by
    have e := eq_add_of_le (Common.one_le_two_mul N hN)
    dsimp only [X]; ipra_lc natEq e
  have cap : Γ ⊢[PRAAx] le (two+monus X one) (pw two b) :=
    le_congr eq (.eqRefl _) (lt_blog_all X)
  refine .orE (lt_or_le b (reportLT N)) ?_ Prf.hyp0
  exact .botE _ (.impE (binary_length_minimal (two+monus X one) b Prf.hyp0) cap.wk)

private theorem report_root_double (N : PTm n) (hN : Γ ⊢[PRAAx] le (num 100) N) :
    Γ ⊢[PRAAx] le (two*succ (isqrt (two*N))) (num 3*succ (isqrt N)) := by
  let S := succ (isqrt N); let u := isqrt (two*N); let a := two*u+one; let b := num 3*S
  have s₁₀ : Γ ⊢[PRAAx] le (num 10) (isqrt N) := Isqrt.le_of_sq_le (by ipra_le sl hN)
  have hS11 : Γ ⊢[PRAAx] le (num 11) S := Order.succ_le_succ s₁₀
  have hN' : Γ ⊢[PRAAx] le N (S*S) :=
    le_congr (.eqRefl _) (congrMul (succ_eq_add_one _).eqSymm (succ_eq_add_one _).eqSymm)
      (le_of_lt (lt_isqrt_succ_sq N))
  have hu : Γ ⊢[PRAAx] le (u*u) (two*(S*S)) := le_trans (isqrt_le (two*N)) (mul_le_mul_left two hN')
  have hu' : Γ ⊢[PRAAx] le u (two*S) := Common.le_of_sq_le (by ipra_le sl hu + 2 * 𝔞 S * 𝔞 S)
  have strict : Γ ⊢[PRAAx] le (succ (a*a)) (b*b) := by
    dsimp only [a, b]; ipra_le 4 * sl hu + 4 * sl hu' + (𝔞 S + 3) * sl hS11 + 31
  refine .orE (lt_or_le b (two*succ u)) ?_ Prf.hyp0
  exact not_succ_le_self (a*a) _ (le_trans strict.wk
    (sq_le_sq (by dsimp only [a]; ipra_le sl (Prf.hyp0 : lt b (two*succ u) :: Γ ⊢[PRAAx] le (succ b) (two*succ u)))))

private theorem report_width_le_scale (N : PTm n) : Γ ⊢[PRAAx] le (reportHT N) (reportScale N) := by
  have h : Γ ⊢[PRAAx] le (reportHT N) (succ (isqrt N)) := by
    dsimp only [reportHT]; ipra_le sl (Common.monus_le_self one (eqb (isqrt N*isqrt N) N))
  dsimp only [reportScale]
  ipra_le sl h + 𝔞 (succ (isqrt N)) * (𝔞 (blog (two*N)) * 𝔞 (blog (two*N)) + 2 * 𝔞 (blog (two*N)))

/-- Pay the literal pair radius from two principal numerators, keeping
the report multiplicity, width, and exact common harmonic scale. -/
theorem report_pair_analytic_payment_of_principal (N q D T₁ T₂ k₁ k₂ : PTm n)
    (hN : Γ ⊢[PRAAx] le (num 100) N) (hD : Γ ⊢[PRAAx] le one D)
    (low : let X := two*N
      let p := sampleClock q (reportJT q N) (reportLT N)
      Γ ⊢[PRAAx] le k₁ (rowErrorDenominator p X D*T₁))
    (high : let X := two*N
      let p := sampleClock q (reportJT q X) (reportLT N)
      Γ ⊢[PRAAx] le k₂ (rowErrorDenominator p X D*T₂)) :
    let X := two*N
    let F := fact (harmonicDyadicHorizon X D)
    let U := harmonicUnit X D
    let L := reportLT N
    let c := num 5637*count q+num 5638
    let E₁ := rowErrorDenominator (sampleClock q (reportJT q N) L) X D
    let E₂ := rowErrorDenominator (sampleClock q (reportJT q X) L) X D
    let R₁ := c*(succ (isqrt N)*(L*L))
    let R₂ := c*(succ (isqrt X)*(L*L))
    let A := E₁*(two*(k₂+R₂*E₂)+reportHT N*E₂)+num 4*(k₁+R₁*E₁)*E₂
    let B := two*E₂*E₁
    let T := num 39467*reportScale N+num 4*T₁+two*T₂
    Γ ⊢[PRAAx] le (A*F) (B*(succ (count q)*(T*U))) := by
  intro X F U L
  let b := succ (blog X); let S := reportScale N; let h := reportHT N
  let C := succ (count q); let c := num 5637*count q+num 5638
  let p₁ := sampleClock q (reportJT q N) L; let p₂ := sampleClock q (reportJT q X) L
  let E₁ := rowErrorDenominator p₁ X D; let E₂ := rowErrorDenominator p₂ X D
  let R₁ := c*(succ (isqrt N)*(L*L)); let R₂ := c*(succ (isqrt X)*(L*L))
  let A := E₁*(two*(k₂+R₂*E₂)+h*E₂)+num 4*(k₁+R₁*E₁)*E₂
  let B := two*E₂*E₁; let T := num 39467*S+num 4*T₁+two*T₂
  have hn : Γ ⊢[PRAAx] le one N := by ipra_le sl hN + 99
  have hx : Γ ⊢[PRAAx] le two X := by dsimp only [X]; ipra_le 2 * sl hn
  have mesh := comparator_harmonic_geometry two X D Common.one_le_two hx hD
  have half : Γ ⊢[PRAAx] le F (two*U) := (harmonic_dyadic_unit_bounds mesh.andE₁ mesh.andE₂).andE₁
  have hC : Γ ⊢[PRAAx] le one C := Common.one_le_succ _
  have hc : Γ ⊢[PRAAx] le c (num 5638*C) := by dsimp only [c, C]; ipra_le 𝔞 (count q)
  have bits : Γ ⊢[PRAAx] le (L*L) (b*b) := sq_le_sq (report_log_le N hn)
  have Rlo : Γ ⊢[PRAAx] le R₁ (num 5638*C*S) := Common.mul_le_mul hc (mul_le_mul_left (succ (isqrt N)) bits)
  have Rhi : Γ ⊢[PRAAx] le (two*R₂) (num 16914*C*S) :=
    le_congr (by dsimp only [R₂]; ipra_ring) (by dsimp only [S,reportScale,b,X]; ipra_ring)
      (Common.mul_le_mul hc (Common.mul_le_mul (report_root_double N hN) bits))
  have width : Γ ⊢[PRAAx] le h (C*S) := by ipra_le sl (report_width_le_scale N) + 𝔞 S * sl hC
  have h₁ : Γ ⊢[PRAAx] le k₁ (E₁*T₁) := low
  have h₂ : Γ ⊢[PRAAx] le k₂ (E₂*T₂) := high
  have paid : Γ ⊢[PRAAx] le A (E₁*E₂*(C*T)) := by
    dsimp only [A, T]
    ipra_le 𝔞 E₁*𝔞 E₂*(sl Rhi + sl width + 4*sl Rlo) +
      4*𝔞 E₂*(sl h₁ + 𝔞 E₁*𝔞 T₁*sl hC) + 2*𝔞 E₁*(sl h₂ + 𝔞 E₂*𝔞 T₂*sl hC)
  change Γ ⊢[PRAAx] le (A*F) ((two*E₂*E₁)*(C*(T*U)))
  ipra_le 𝔞 A * sl half + 2 * 𝔞 U * sl paid

/-- The pair's analytic radius pays its two principal retiming errors, the
difference in smoothing widths, and the original counted report radius. -/
theorem literal_report_pair_analytic_payment (N q D T₁ T₂ : PTm n)
    (hN : Γ ⊢[PRAAx] le (num 100) N) (hD : Γ ⊢[PRAAx] le one D)
    (low : let X := two*N
      let p := sampleClock q (reportJT q N) (reportLT N)
      Γ ⊢[PRAAx] le (principalRowError p N (reportHT N) X D) (rowErrorDenominator p X D*T₁))
    (high : let X := two*N
      let p := sampleClock q (reportJT q X) (reportLT N)
      Γ ⊢[PRAAx] le (principalRowError p X (reportHT X) X D) (rowErrorDenominator p X D*T₂)) :
    let X := two*N
    let F := fact (harmonicDyadicHorizon X D)
    let U := harmonicUnit X D
    let A := literalReportPairRadius N q D
    let T := num 39467*reportScale N+num 4*T₁+two*T₂
    Γ ⊢[PRAAx] le (A.1*F) (A.2*(succ (count q)*(T*U))) :=
  report_pair_analytic_payment_of_principal N q D T₁ T₂ _ _ hN hD low high

/-- The centered and finite-row budgets fit the original comparator
allowance whenever their reserves fit the remaining coefficient. -/
theorem literal_report_reserves_fit (N P₁ P₂ W₁ W₂ : PTm n)
    (reserved : Γ ⊢[PRAAx] le (num 4*P₁+two*P₂+two*W₁+W₂+one) (num 6033*reportScale N)) :
    Γ ⊢[PRAAx] le (num 39467*reportScale N+num 4*P₁+two*P₂+two*W₁+W₂+one) (num 45500*reportScale N) := by
  ipra_le sl reserved

/-- Both principal and finite-row budgets at their report scales fit
the reserve left by the centered pair. -/
theorem report_row_reserves_fit (N : PTm n) (hN : Γ ⊢[PRAAx] le (num 100) N) :
    let X := two*N
    let L := reportLT N
    let S₁ := succ (isqrt N)*(L*L)
    let S₂ := succ (isqrt X)*(L*L)
    let P₁ := two*S₁+num 3
    let P₂ := two*S₂+num 3
    let W := num 18*reportScale N
    Γ ⊢[PRAAx] le (num 4*P₁+two*P₂+two*W+W+one) (num 6033*reportScale N) := by
  intro X L
  let b := succ (blog X); let S := reportScale N
  let S₁ := succ (isqrt N)*(L*L); let S₂ := succ (isqrt X)*(L*L)
  have hn : Γ ⊢[PRAAx] le one N := by ipra_le sl hN + 99
  have hb : Γ ⊢[PRAAx] le (L*L) (b*b) := sq_le_sq (report_log_le N hn)
  have lo : Γ ⊢[PRAAx] le S₁ S := mul_le_mul_left (succ (isqrt N)) hb
  have hi : Γ ⊢[PRAAx] le (two*S₂) (num 3*S) :=
    le_congr (by dsimp only [S₂]; ipra_ring) (by dsimp only [S,reportScale,X,b]; ipra_ring)
      (Common.mul_le_mul (report_root_double N hN) hb)
  have unit : Γ ⊢[PRAAx] le one S :=
    Common.one_le_mul _ _ (Common.one_le_succ _)
      (Common.one_le_mul b b (Common.one_le_succ _) (Common.one_le_succ _))
  change Γ ⊢[PRAAx] le (num 4*(two*S₁+num 3)+two*(two*S₂+num 3)+two*(num 18*S)+num 18*S+one)
    (num 6033*S)
  ipra_le 8*sl lo + 2*sl hi + 19*sl unit + 5946*𝔞 S

/-- The literal comparator in the extra divisor context uses exactly the
same cutoff-based scale. -/
theorem shifted_comparator_allowance (t : PTm 2) :
    Syn.shift (ComparatorHarmonicProgressions.comparatorHarmonicAllowance t) =
      num 45500*reportScale (Syn.shift (cutoffTm t)) := by
  change Syn.shift (num 45500*reportScale (cutoffTm t)) = _
  simp only [reportScale, Syn.shift, blog, isqrt, subst_ap1, PTm.subst_succ, PTm.subst_mul, PTm.subst_num, PTm.subst_zero]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterPerronAnalyticPayment
