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
open RetainedCharacterPerronTwoCutoff (literalReportRadius literalReportPairRadius)
open RetainedComparatorHarmonicCutoff (rowErrorDenominator)
open RetainedComparatorHarmonicRetiming (comparator_harmonic_geometry)
open RetainedPrincipalFiniteEulerSchedule (sampleClock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The power of the report logarithm and the floor-root factor in the
literal harmonic progression allowance. -/
def reportScale (N : PTm n) : PTm n :=
  let b := succ (blog (two*N))
  succ (isqrt N)*(b*b)

/-- The original report precision fits the comparator logarithmic term. -/
theorem report_log_le (N : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] le (reportLT N) (succ (blog (two*N))) := by
  let X := two*N
  let b := succ (blog X)
  have hX : Γ ⊢[PRAAx] le one X := Common.one_le_two_mul N hN
  have eq : Γ ⊢[PRAAx] succ X ≐ two+monus X one :=
    (succ_eq_add_one X).eqTrans ((congrAdd (eq_add_of_le hX) (.eqRefl one)).eqTrans (by ipra_ring))
  have cap : Γ ⊢[PRAAx] le (two+monus X one) (pw two b) :=
    le_congr eq (.eqRefl _) (lt_blog_all X)
  refine .orE (lt_or_le b (reportLT N)) ?_ Prf.hyp0
  exact .botE _ (.impE (binary_length_minimal (two+monus X one) b Prf.hyp0) cap.wk)

private theorem report_root_double (N : PTm n) (hN : Γ ⊢[PRAAx] le (num 100) N) :
    Γ ⊢[PRAAx] le (two*succ (isqrt (two*N))) (num 3*succ (isqrt N)) := by
  let S := succ (isqrt N)
  let u := isqrt (two*N)
  let a := two*u+one
  let b := num 3*S
  have s₁₀ : Γ ⊢[PRAAx] le (num 10) (isqrt N) :=
    Isqrt.le_of_sq_le (le_congr (by ipra_ring) (.eqRefl _) hN)
  have s₉ : Γ ⊢[PRAAx] le (num 9) S := le_trans (le_succ_self (num 9)) (le_trans s₁₀ (le_succ_self _))
  have s₂ : Γ ⊢[PRAAx] le two S := le_trans (le_of_eq_add (d := num 7) (by ipra_ring)) s₉
  have hN' : Γ ⊢[PRAAx] le N (S*S) :=
    le_congr (.eqRefl _) (congrMul (succ_eq_add_one _).eqSymm (succ_eq_add_one _).eqSymm)
      (le_of_lt (lt_isqrt_succ_sq N))
  have hu : Γ ⊢[PRAAx] le (u*u) (two*(S*S)) := le_trans (isqrt_le (two*N)) (mul_le_mul_left two hN')
  have hu' : Γ ⊢[PRAAx] le u (two*S) := Common.le_of_sq_le
    (le_trans hu (le_congr (.eqRefl _) (by ipra_ring) (le_add_right (two*(S*S)) (two*(S*S)))))
  have hlinear : Γ ⊢[PRAAx] le (num 8*S+two) (S*S) :=
    le_trans (le_congr (.eqRefl _) (by ipra_ring) (add_le_add_left (num 8*S) s₂)) (mul_le_mul_right S s₉)
  have hw := mul_le_mul_left (num 4) hu
  have hv := mul_le_mul_left (num 4) hu'
  have strict : Γ ⊢[PRAAx] le (succ (a*a)) (b*b) := by
    unfold a b
    ipra_le sl hw + sl hv + sl hlinear
  refine .orE (lt_or_le b (two*succ u)) ?_ Prf.hyp0
  have hb : (lt b (two*succ u) :: Γ) ⊢[PRAAx] le (succ b) (two*succ u) := Prf.hyp0
  have cancel : (lt b (two*succ u) :: Γ) ⊢[PRAAx] le b a :=
    le_of_add_le_add_right (c := one) (le_congr (succ_eq_add_one b)
      (by unfold a; ipra_ring) hb)
  exact not_succ_le_self (a*a) _ (le_trans strict.wk (sq_le_sq cancel))

private theorem report_width_le_scale (N : PTm n) : Γ ⊢[PRAAx] le (reportHT N) (reportScale N) := by
  let S := succ (isqrt N)
  let b := succ (blog (two*N))
  have h : Γ ⊢[PRAAx] le (reportHT N) S := le_congr (.eqRefl _) (succ_eq_add_one (isqrt N)).eqSymm
    (add_le_add_left (isqrt N) (Common.monus_le_self _ _))
  have l : Γ ⊢[PRAAx] le one (b*b) := Common.one_le_mul _ _ (Common.one_le_succ _) (Common.one_le_succ _)
  exact le_trans h (le_congr (Common.mul_one_right S) (.eqRefl _) (mul_le_mul_left S l))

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
  let X := two*N
  let F := fact (harmonicDyadicHorizon X D)
  let U := harmonicUnit X D
  let L := reportLT N
  let b := succ (blog X)
  let S := reportScale N
  let h := reportHT N
  let C := succ (count q)
  let c := num 5637*count q+num 5638
  let p₁ := sampleClock q (reportJT q N) L
  let p₂ := sampleClock q (reportJT q X) L
  let E₁ := rowErrorDenominator p₁ X D
  let E₂ := rowErrorDenominator p₂ X D
  let E := E₁*E₂
  let R₁ := c*(succ (isqrt N)*(L*L))
  let R₂ := c*(succ (isqrt X)*(L*L))
  let A := E₁*(two*(k₂+R₂*E₂)+h*E₂)+num 4*(k₁+R₁*E₁)*E₂
  let B := two*E₂*E₁
  let T := num 39467*S+num 4*T₁+two*T₂
  have hn := le_trans (Common.one_le_succ (num 99)) hN
  have hx : Γ ⊢[PRAAx] le two X :=
    le_congr (Common.mul_one_right two) (.eqRefl _) (mul_le_mul_left two hn)
  have mesh := comparator_harmonic_geometry two X D Common.one_le_two hx hD
  have half : Γ ⊢[PRAAx] le F (two*U) := (harmonic_dyadic_unit_bounds mesh.andE₁ mesh.andE₂).andE₁
  have hC : Γ ⊢[PRAAx] le one C := Common.one_le_succ _
  have hc : Γ ⊢[PRAAx] le c (num 5638*C) := by
    unfold c C
    ipra_le sl (zero_le (count q))
  have bits : Γ ⊢[PRAAx] le (L*L) (b*b) := sq_le_sq (report_log_le N hn)
  have Rlo : Γ ⊢[PRAAx] le R₁ (num 5638*C*S) :=
    Common.mul_le_mul hc (mul_le_mul_left (succ (isqrt N)) bits)
  have Rhi : Γ ⊢[PRAAx] le (two*R₂) (num 16914*C*S) := by
    have hs : Γ ⊢[PRAAx] le (two*succ (isqrt X)) (num 3*succ (isqrt N)) := report_root_double N hN
    exact le_congr (by dsimp only [R₂]; ipra_ring) (by dsimp only [S,reportScale,b,X]; ipra_ring)
      (Common.mul_le_mul hc (Common.mul_le_mul hs bits))
  have width : Γ ⊢[PRAAx] le h (C*S) :=
    le_trans (report_width_le_scale N)
      (le_congr (one_mul S) (.eqRefl _) (mul_le_mul_right S hC))
  have h₁ : Γ ⊢[PRAAx] le k₁ (E₁*T₁) := low
  have h₂ : Γ ⊢[PRAAx] le k₂ (E₂*T₂) := high
  have lPay : Γ ⊢[PRAAx] le (num 4*k₁*E₂) (E*(C*(num 4*T₁))) :=
    le_congr (by ipra_ring) (by unfold E; ipra_ring)
      (mul_le_mul_left (num 4*E₂) (le_trans h₁
        (le_congr (one_mul (E₁*T₁)) (.eqRefl _) (mul_le_mul_right (E₁*T₁) hC))))
  have hPay : Γ ⊢[PRAAx] le (two*k₂*E₁) (E*(C*(two*T₂))) :=
    le_congr (by ipra_ring) (by unfold E; ipra_ring)
      (mul_le_mul_left (two*E₁) (le_trans h₂
        (le_congr (one_mul (E₂*T₂)) (.eqRefl _) (mul_le_mul_right (E₂*T₂) hC))))
  have reports : Γ ⊢[PRAAx] le (E*(two*R₂+h+num 4*R₁)) (E*(C*(num 39467*S))) :=
    mul_le_mul_left E (le_congr (.eqRefl _) (by ipra_ring)
      (add_le_add₂ (add_le_add₂ Rhi width) (mul_le_mul_left (num 4) Rlo)))
  have split : Γ ⊢[PRAAx] (E*(two*R₂+h+num 4*R₁)+num 4*k₁*E₂+two*k₂*E₁) ≐ A := by
    unfold E A
    ipra_ring
  have paid : Γ ⊢[PRAAx] le A (E*(C*T)) :=
    le_congr split (by unfold T; ipra_ring) (add_le_add₂ (add_le_add₂ reports lPay) hPay)
  have factor : Γ ⊢[PRAAx] E*(C*T)*(two*U) ≐ B*(C*(T*U)) := by
    unfold E B
    ipra_ring
  exact le_trans (mul_le_mul_left A half)
    (le_congr (.eqRefl _) factor (mul_le_mul_right (two*U) paid))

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
    Γ ⊢[PRAAx] le (num 39467*reportScale N+num 4*P₁+two*P₂+two*W₁+W₂+one) (num 45500*reportScale N) :=
  le_congr (by ipra_ring) (by ipra_ring) (add_le_add_left (num 39467*reportScale N) reserved)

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
  let X := two*N
  let L := reportLT N
  let b := succ (blog X)
  let S := reportScale N
  let S₁ := succ (isqrt N)*(L*L)
  let S₂ := succ (isqrt X)*(L*L)
  have hn := le_trans (Common.one_le_succ (num 99)) hN
  have hb : Γ ⊢[PRAAx] le (L*L) (b*b) := sq_le_sq (report_log_le N hn)
  have lo : Γ ⊢[PRAAx] le S₁ S := mul_le_mul_left (succ (isqrt N)) hb
  have hi : Γ ⊢[PRAAx] le (two*S₂) (num 3*S) :=
    le_congr (by unfold S₂; ipra_ring) (by dsimp only [S,reportScale,X,b]; ipra_ring)
      (Common.mul_le_mul (report_root_double N hN) hb)
  have unit : Γ ⊢[PRAAx] le one S :=
    Common.one_le_mul _ _ (Common.one_le_succ _)
      (Common.one_le_mul b b (Common.one_le_succ _) (Common.one_le_succ _))
  change Γ ⊢[PRAAx] le (num 4*(two*S₁+num 3)+two*(two*S₂+num 3)+two*(num 18*S)+num 18*S+one)
    (num 6033*S)
  ipra_le 8*sl lo + 2*sl hi + 19*sl unit + 5946*sl (zero_le S)

/-- The literal comparator in the extra divisor context uses exactly the
same cutoff-based scale. -/
theorem shifted_comparator_allowance (t : PTm 2) :
    Syn.shift (ComparatorHarmonicProgressions.comparatorHarmonicAllowance t) =
      num 45500*reportScale (Syn.shift (cutoffTm t)) := by
  change Syn.shift (num 45500*reportScale (cutoffTm t)) = _
  simp only [reportScale, Syn.shift, blog, isqrt, subst_ap1, PTm.subst_succ, PTm.subst_mul, PTm.subst_num, PTm.subst_zero]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterPerronAnalyticPayment
