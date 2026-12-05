import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedVaryingEulerLogOrderSum

/-! Compare the finite hyperbolic Euler moment with the next sampled
Dirichlet moment, through the same original cutoff and point. -/

set_option autoImplicit false
set_option maxHeartbeats 590000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVaryingEulerLogHead

open_ipra
open LeanProofs.IPRA.Analysis
open GeneratedExponentTables (count)
open CharacterRootPhaseCutoffs (phasePrecisionFloor subst_phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalFiniteSum (sum)
open GaussianRationalFubini (rowSumBody row_sum_at)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open RetainedPrimePowerEulerLine (source subst_source)
open RetainedVaryingEulerCoefficient (higher_coefficient logError clocks splitLogError subst_splitLogError)
open RetainedVaryingEulerCutoff (data subst_data rowBudget subst_rowBudget cutoffClocks)
open RetainedVaryingEulerLogCutoff (cutoffData subst_cutoffData)
open RetainedVaryingEulerLogOrderSum (dividendOrderMatrix higher_dividend_row higher_prefix_as_hyperbolas
  hyperbolaOrderBody)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def momentBudget (X B l p k : PTm n) : PTm n :=
  let U := unit l
  let D := unit p*U
  (succ X*splitLogError B k)*D+(pw B k*rowBudget X B l p)*U

ipra_subst momentBudget [subst_unit,subst_splitLogError,subst_rowBudget,PTm.subst_succ,pw]

private theorem moment_budget_mono (X M B l p k : PTm n) (h : Γ ⊢[PRAAx] le M X) :
    Γ ⊢[PRAAx] le (momentBudget M B l p k) (momentBudget X B l p k) := by
  have cap : Γ ⊢[PRAAx] le (logError M) (logError X) := by
    unfold logError RetainedValuationLogarithm.valuationError
    exact mul_le_mul_left _ (Common.mul_le_mul (Order.succ_le_succ h)
      (add_le_add_left two (mul_le_mul_left two h)))
  have length := Order.succ_le_succ h
  have coefficient : Γ ⊢[PRAAx] le (rowBudget M B l p) (rowBudget X B l p) :=
    Common.add_le_add (mul_le_mul_right (unit l) (mul_le_mul_right (B*ChangedLevelPrimeFactor.sampleCost) length))
      (mul_le_mul_right (unit p) cap)
  exact Common.add_le_add
    (mul_le_mul_right (unit p*unit l) (mul_le_mul_right (splitLogError B k) length))
    (mul_le_mul_right (unit l) (mul_le_mul_left (pw B k) coefficient))

/-- The original hyperbolic cutoff of the binomial Euler product
approximates the next literal logarithmic head with explicit uniform
errors for the original phase and logarithm clocks. -/
theorem hyperbolas_near_log_head (q o c l K p a b u v den X B k : PTm n)
    (hs : Γ ⊢[PRAAx] source q o c p den) (hb : Γ ⊢[PRAAx] le one b)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor p) c)
    (hK : Γ ⊢[PRAAx] cutoffClocks X K p a b u v den)
    (hB : Γ ⊢[PRAAx] le X (unit B)) :
    let D := unit l*(unit p*unit l)
    let x := cutoffData l k (data q o c l K p a b u v den)
    let y := RawCharacterFractionalLogWeight.data q o c K p l a b u v den (succ k)
    Γ ⊢[PRAAx] distanceBounded (sum hyperbolaOrderBody (succ k) (pairT X x))
      (sum RawCharacterFractionalLogWeight.body X y) (X*momentBudget X B l p k) D := by
  intro D x y
  let input := data q o c l K p a b u v den
  let f := rowSumBody dividendOrderMatrix
  let g := RawCharacterFractionalLogWeight.body
  have hD : Γ ⊢[PRAAx] le one D :=
    positive_product _ _ (unit_positive l)
      (positive_product _ _ (unit_positive p) (unit_positive l))
  have rows : Γ ⊢[PRAAx] termsDistance f g X (pairT (succ k) (pairT X x)) y
      (momentBudget X B l p k) D := by
    refine .allI (.impI ?_)
    simp only [D,x,y,Syn.shift,subst_pairT,subst_cutoffData,subst_data,RawCharacterFractionalLogWeight.subst_data,
      subst_momentBudget,subst_unit,PTm.subst_succ,PTm.subst_mul]
    let sh (w : PTm n) := Syn.shift w
    let i : PTm (n+1) := var 0
    let Δ := Γ.map Fm.shift
    let Ω := lt i (sh X) :: Δ
    let x' := cutoffData (sh l) (sh k)
      (data (sh q) (sh o) (sh c) (sh l) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den))
    have hs' : Δ ⊢[PRAAx] source (sh q) (sh o) (sh c) (sh p) (sh den) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_source] using hs.shift
    have hc' : Δ ⊢[PRAAx] le (phasePrecisionFloor (sh p)) (sh c) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,subst_phasePrecisionFloor] using hc.shift
    have hB' : Δ ⊢[PRAAx] le (sh X) (unit (sh B)) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,subst_unit] using hB.shift
    have hi : Ω ⊢[PRAAx] lt i (sh X) := Prf.hyp0
    have clock : Ω ⊢[PRAAx] clocks (succ i) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den) :=
      hK.allOpen.wk.impE hi
    have src := hs'.wk (ψ := lt i (sh X))
    have first := (row_sum_at (Γ := Ω) dividendOrderMatrix i (succ (sh k)) (pairT (sh X) x')).eqTrans
      (higher_dividend_row (sh q) (sh o) (sh c) (sh l) (sh K) (sh p) (sh a) (sh b)
        (sh u) (sh v) (sh den) i (sh X) (sh k) hi)
    have original := RawCharacterFractionalLogWeight.body_at (Γ := Ω) (sh q) (sh o) (sh c) (sh K)
      (sh p) (sh l) (sh a) (sh b) (sh u) (sh v) (sh den) (succ (sh k)) i src.andE₁
    have second := original.eqTrans (qmul_commutative _ _)
    have near := higher_coefficient (Γ := Ω) (sh q) (sh o) (sh c) (sh l) (sh K) (sh p) (sh a) (sh b)
      (sh u) (sh v) (sh den) (succ i) (sh B) (sh k) src.andE₁ src.andE₂.andE₁
      (Common.one_le_succ i) (Order.shift_one_le hb).wk src.andE₂.andE₂.andE₂.andE₂ hc'.wk clock
      (le_trans hi hB'.wk)
    have denPositive : Ω ⊢[PRAAx] le one (unit (sh l)*(unit (sh p)*unit (sh l))) :=
      positive_product _ _ (unit_positive (sh l))
        (positive_product _ _ (unit_positive (sh p)) (unit_positive (sh l)))
    exact distance_congr first.eqSymm second.eqSymm (.eqRefl _) (.eqRefl _)
      (distance_radius_mono_same denPositive (moment_budget_mono (sh X) (succ i) (sh B) (sh l) (sh p) (sh k) hi) near)
  have near := sum_distance f g X (pairT (succ k) (pairT X x)) y (momentBudget X B l p k) D hD rows
  exact distance_congr (higher_prefix_as_hyperbolas l k input X)
    (.eqRefl _) (.eqRefl _) (.eqRefl _) near

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVaryingEulerLogHead
