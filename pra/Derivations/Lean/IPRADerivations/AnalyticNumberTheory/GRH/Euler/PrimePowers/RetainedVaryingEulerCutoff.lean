import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedVaryingEulerCoefficient
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterFractionalLogWeight
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedGaussianDirichletHyperbola
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedPrimePowerEulerLine

/-! Compare the actual hyperbolically truncated Euler and Dirichlet
product with the first literal logarithmic head at a rational real part. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVaryingEulerCutoff

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Signum (sg_zero sg_succ)
open LeanProofs.IPRA.Foundations.BoundedFormulas (at1 at1_subst)
open LeanProofs.IPRA.Foundations.BoundedSyntax (pack projections projections_pack subst_pack)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open GaussianDominantPairAlgebra (radiusPoint radius_congr)
open CharacterRootPhaseCutoffs (phasePrecisionFloor subst_phasePrecisionFloor)
open ChangedLevelPrimeFactor (primeSample subst_primeSample sampleCost subst_sampleCost)
open GeneratedExponentTables (count subst_count)
open RetainedVaryingEulerCoefficient
  (convRow convolution clocks subst_clocks derivative_coefficient conv_row_as_euler_product eulerTerm logError)
open RetainedPrimePowerConvolution (divisorBit divisor_log_zero)
open RetainedGaussianDirichletHyperbola (cell cellBody cell_body_at factorBody
  positive_divisor_row_of_zero_first divisor_convolution_as_hyperbola)
open RetainedEulerWeightedProduct (logWeight subst_logWeight)
open StandardGaussianFiniteFolds (naturalPoint)
open RetainedPrimePowerEulerLine (source)
open RawCharacterFractionalLogWeight (first_term)
open RetainedValuationLogarithm (valuationError)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (q o c l K p a b u v den : PTm n) : PTm n := pack ![q,o,c,l,K,p,a,b,u,v,den]

ipra_subst data [subst_pack]

private def field (i : Fin 11) (x : PTm n) : PTm n := at1 (projections 11 i) x

private theorem subst_field {r : ℕ} (i : Fin 11) (σ : Fin n → PTm r) (x : PTm n) :
    Syn.subst σ (field i x) = field i (Syn.subst σ x) := at1_subst _ _ _

private theorem subst_convolution {r : ℕ} (σ : Fin n → PTm r) (q o c l K p a b u v den m : PTm n) :
    Syn.subst σ (convolution q o c l K p a b u v den m) =
      convolution (Syn.subst σ q) (Syn.subst σ o) (Syn.subst σ c) (Syn.subst σ l) (Syn.subst σ K) (Syn.subst σ p)
        (Syn.subst σ a) (Syn.subst σ b) (Syn.subst σ u) (Syn.subst σ v) (Syn.subst σ den) (Syn.subst σ m) := by
  simp only [convolution,subst_sum,RetainedVaryingEulerCoefficient.subst_data,PTm.subst_succ]

def convolutionBody : PTm 2 :=
  let x := var 1
  convolution (field 0 x) (field 1 x) (field 2 x) (field 3 x) (field 4 x) (field 5 x)
    (field 6 x) (field 7 x) (field 8 x) (field 9 x) (field 10 x) (succ (var 0))

theorem convolution_body_at (q o c l K p a b u v den i : PTm n) :
    Γ ⊢[PRAAx] inst2 convolutionBody i (data q o c l K p a b u v den) ≐
      convolution q o c l K p a b u v den (succ i) := by
  let xs : Fin 11 → PTm n := ![q,o,c,l,K,p,a,b,u,v,den]
  let x := data q o c l K p a b u v den
  have get (j : Fin 11) : Γ ⊢[PRAAx] field j x ≐ xs j := projections_pack xs j
  simp only [convolutionBody,inst2,subst_convolution,subst_field,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,PTm.subst_succ]
  have eq : Γ ⊢[PRAAx] convolution (field 0 x) (field 1 x) (field 2 x) (field 3 x) (field 4 x) (field 5 x)
      (field 6 x) (field 7 x) (field 8 x) (field 9 x) (field 10 x) (succ i) ≐
      convolution (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5) (xs 6) (xs 7) (xs 8) (xs 9) (xs 10) (succ i) := by
    ipra_congr (convolution (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)
      (var 6) (var 7) (var 8) (var 9) (var 10) (var 11) : PTm 12)
      with [get 0,get 1,get 2,get 3,get 4,get 5,get 6,get 7,get 8,get 9,get 10,.eqRefl (succ i)]
      using [subst_convolution]
  simpa [xs] using eq

def dirichletBody : PTm 2 :=
  let x := var 1
  primeSample (field 0 x) (field 1 x) (field 2 x) (field 4 x) (field 5 x) (var 0)
    (field 6 x) (field 7 x) (field 8 x) (field 9 x) (field 10 x)

theorem dirichlet_body_at (q o c l K p a b u v den m : PTm n) :
    Γ ⊢[PRAAx] inst2 dirichletBody m (data q o c l K p a b u v den) ≐
      primeSample q o c K p m a b u v den := by
  let xs : Fin 11 → PTm n := ![q,o,c,l,K,p,a,b,u,v,den]
  let x := data q o c l K p a b u v den
  have get (j : Fin 11) : Γ ⊢[PRAAx] field j x ≐ xs j := projections_pack xs j
  simp only [dirichletBody,inst2,subst_primeSample,subst_field,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have eq : Γ ⊢[PRAAx] primeSample (field 0 x) (field 1 x) (field 2 x) (field 4 x) (field 5 x) m
      (field 6 x) (field 7 x) (field 8 x) (field 9 x) (field 10 x) ≐
      primeSample (xs 0) (xs 1) (xs 2) (xs 4) (xs 5) m (xs 6) (xs 7) (xs 8) (xs 9) (xs 10) := by
    ipra_congr (primeSample (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)
      (var 7) (var 8) (var 9) (var 10) : PTm 11)
      with [get 0,get 1,get 2,get 4,get 5,.eqRefl _,get 6,get 7,get 8,get 9,get 10]
  simpa [xs] using eq

def eulerBody : PTm 2 := qmul (logWeight (field 3 (var 1)) (var 0)) dirichletBody

theorem euler_body_at (q o c l K p a b u v den m : PTm n) :
    Γ ⊢[PRAAx] inst2 eulerBody m (data q o c l K p a b u v den) ≐
      eulerTerm q o c l K p a b u v den m := by
  let xs : Fin 11 → PTm n := ![q,o,c,l,K,p,a,b,u,v,den]
  let x := data q o c l K p a b u v den
  have get : Γ ⊢[PRAAx] field 3 x ≐ l := projections_pack xs 3
  have logRead : Γ ⊢[PRAAx] logWeight (field 3 x) m ≐ logWeight l m := by
    ipra_congr (logWeight (var 0) (var 1) : PTm 2) with [get,.eqRefl _]
  change Γ ⊢[PRAAx] inst2 eulerBody m x ≐ qmul (logWeight l m) _
  simp only [eulerBody,inst2,GaussianRationalHorner.subst_qmul,subst_logWeight,subst_field,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact qmul_congr logRead (dirichlet_body_at q o c l K p a b u v den m)

private abbrev matrixBody : PTm 3 := cellBody eulerBody dirichletBody

private theorem cell_as_convolution_row (q o c l K p a b u v den i j : PTm n) :
    Γ ⊢[PRAAx] inst3 matrixBody i j (data q o c l K p a b u v den) ≐
      convRow q o c l K p a b u v den (succ i) (succ j) := by
  let m := succ i
  let d := succ j
  have bit : Γ ⊢[PRAAx] divisorBit m d ≐ eqb (rem m d) zero :=
    (congrMul (sg_succ j) (.eqRefl _)).eqTrans (one_mul _)
  have mask : Γ ⊢[PRAAx] radiusPoint (eqb (rem m d) zero) one ≐ naturalPoint (divisorBit m d) :=
    radius_congr bit.eqSymm (.eqRefl one)
  rw [cell_body_at]
  refine (qmul_congr mask (qmul_congr (euler_body_at q o c l K p a b u v den d)
    (dirichlet_body_at q o c l K p a b u v den (quo m d)))).eqTrans ?_
  exact (conv_row_as_euler_product q o c l K p a b u v den m d).eqSymm

/-- Hyperbolic cutoff of the two actual weighted finite series. -/
def hyperbolicProduct (q o c l K p a b u v den X : PTm n) : PTm n :=
  sum (factorBody eulerBody dirichletBody) X (pairT X (data q o c l K p a b u v den))

theorem convolution_as_hyperbolic_product (q o c l K p a b u v den X : PTm n) :
    Γ ⊢[PRAAx] sum convolutionBody X (data q o c l K p a b u v den) ≐
      hyperbolicProduct q o c l K p a b u v den X := by
  let x := data q o c l K p a b u v den
  refine divisor_convolution_as_hyperbola eulerBody dirichletBody convolutionBody X x (.allI (.impI ?_))
  simp only [x,Syn.shift,subst_data]
  let sh (w : PTm n) := Syn.shift w
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh X) :: Γ.map Fm.shift
  let y := data (sh q) (sh o) (sh c) (sh l) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den)
  let z := RetainedVaryingEulerCoefficient.data (sh q) (sh o) (sh c) (sh l) (sh K) (sh p)
    (sh a) (sh b) (sh u) (sh v) (sh den) (succ i)
  have first := RetainedVaryingEulerCoefficient.body_at (Γ := Δ) (sh q) (sh o) (sh c) (sh l)
    (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den) (succ i) zero
  have mask := divisor_log_zero (Γ := Δ) (sh l) (succ i) zero (mul_eq_zero_of_left sg_zero)
  have firstEq := first.eqTrans ((qmul_congr mask (.eqRefl _)).eqTrans (qmul_zero_left _))
  have hrow : Δ ⊢[PRAAx] GaussianRationalFubini.row matrixBody i (succ i) y ≐
      sum RetainedVaryingEulerCoefficient.body (succ (succ i)) z := by
    refine (positive_divisor_row_of_zero_first eulerBody dirichletBody RetainedVaryingEulerCoefficient.body i
      y z firstEq ?_).eqSymm
    refine .allI (.impI ?_)
    simp only [y,z,Syn.shift,subst_data,RetainedVaryingEulerCoefficient.subst_data,PTm.subst_succ]
    let sh₂ (w : PTm (n+1)) := Syn.shift w
    let j : PTm (n+2) := var 0
    let Δ₂ := lt j (succ (sh₂ i)) :: Δ.map Fm.shift
    have divisor := RetainedVaryingEulerCoefficient.body_at (Γ := Δ₂)
      (sh₂ (sh q)) (sh₂ (sh o)) (sh₂ (sh c)) (sh₂ (sh l)) (sh₂ (sh K)) (sh₂ (sh p))
      (sh₂ (sh a)) (sh₂ (sh b)) (sh₂ (sh u)) (sh₂ (sh v)) (sh₂ (sh den)) (succ (sh₂ i)) (succ j)
    have cell := cell_as_convolution_row (Γ := Δ₂) (sh₂ (sh q)) (sh₂ (sh o)) (sh₂ (sh c))
      (sh₂ (sh l)) (sh₂ (sh K)) (sh₂ (sh p)) (sh₂ (sh a)) (sh₂ (sh b)) (sh₂ (sh u))
      (sh₂ (sh v)) (sh₂ (sh den)) (sh₂ i) j
    exact divisor.eqTrans cell.eqSymm
  exact hrow.eqTrans (convolution_body_at (sh q) (sh o) (sh c) (sh l) (sh K) (sh p)
    (sh a) (sh b) (sh u) (sh v) (sh den) i).eqSymm

def cutoffClocks (X K p a b u v den : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift X) ⟶ clocks (succ (var 0)) (Syn.shift K) (Syn.shift p)
    (Syn.shift a) (Syn.shift b) (Syn.shift u) (Syn.shift v) (Syn.shift den))

ipra_subst cutoffClocks [subst_clocks,Syn.subst_shift,Syn.shift_subst,PTm.subst_succ]

private theorem subst_logError {r : ℕ} (σ : Fin n → PTm r) (m : PTm n) :
    Syn.subst σ (logError m) = logError (Syn.subst σ m) := by
  let R : PTm n := pw (num 3) (num 8)*num 3
  let R' : PTm r := pw (num 3) (num 8)*num 3
  change Syn.subst σ (R*(succ m*(two+two*m))) =
    R'*(succ (Syn.subst σ m)*(two+two*Syn.subst σ m))
  simp only [R,R',pw,two,subst_ap2,PTm.subst_num,PTm.subst_mul,PTm.subst_add,PTm.subst_succ,PTm.subst_zero]

private theorem log_error_mono {m M : PTm n} (h : Γ ⊢[PRAAx] le m M) :
    Γ ⊢[PRAAx] le (logError m) (logError M) := by
  unfold logError valuationError
  exact mul_le_mul_left _ (Common.mul_le_mul (Order.succ_le_succ h)
    (add_le_add_left two (mul_le_mul_left two h)))

def rowBudget (X B l p : PTm n) : PTm n :=
  (succ X*(B*sampleCost))*unit l+logError X*unit p

ipra_subst rowBudget [subst_logError,subst_sampleCost,subst_unit,PTm.subst_succ]

private theorem one_derivative_row (q o c l K p a b u v den X B i : PTm n)
    (hs : Γ ⊢[PRAAx] source q o c p den) (hb : Γ ⊢[PRAAx] le one b)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor p) c)
    (hK : Γ ⊢[PRAAx] clocks (succ i) K p a b u v den)
    (hi : Γ ⊢[PRAAx] lt i X) (hB : Γ ⊢[PRAAx] le X (unit B)) :
    Γ ⊢[PRAAx] distanceBounded (convolution q o c l K p a b u v den (succ i))
      (RawCharacterFractionalLogWeight.term q o c K p l (succ i) a b u v den one)
      (rowBudget X B l p) (unit p*unit l) := by
  have hle : Γ ⊢[PRAAx] le (succ (succ i)) (succ X) := Order.succ_le_succ hi
  have numBound := Common.add_le_add (mul_le_mul_right (unit l) (mul_le_mul_right (B*sampleCost) hle))
    (mul_le_mul_right (unit p) (log_error_mono hi))
  have hUl := positive_product _ _ (unit_positive (Γ := Γ) p) (unit_positive l)
  have actual := derivative_coefficient q o c l K p a b u v den (succ i) B hs.andE₁ hs.andE₂.andE₁
    (Common.one_le_succ _) hb hs.andE₂.andE₂.andE₂.andE₂ hc hK (le_trans hi hB)
  exact distance_congr (.eqRefl _)
    (first_term q o c K p l (succ i) a b u v den).eqSymm (.eqRefl _) (.eqRefl _)
    (distance_radius_mono_same hUl numBound actual)

/-- The first literal logarithmic head approximates the actual Euler
and Dirichlet product through the same finite hyperbolic cutoff. -/
theorem hyperbolic_product_near_log_head (q o c l K p a b u v den X B : PTm n)
    (hs : Γ ⊢[PRAAx] source q o c p den) (hb : Γ ⊢[PRAAx] le one b)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor p) c)
    (hK : Γ ⊢[PRAAx] cutoffClocks X K p a b u v den)
    (hB : Γ ⊢[PRAAx] le X (unit B)) :
    Γ ⊢[PRAAx] distanceBounded (hyperbolicProduct q o c l K p a b u v den X)
      (sum RawCharacterFractionalLogWeight.body X
        (RawCharacterFractionalLogWeight.data q o c K p l a b u v den one))
      (X*rowBudget X B l p) (unit p*unit l) := by
  let x := data q o c l K p a b u v den
  let y := RawCharacterFractionalLogWeight.data q o c K p l a b u v den one
  let body := RawCharacterFractionalLogWeight.body
  have rows : Γ ⊢[PRAAx] termsDistance convolutionBody body X x y (rowBudget X B l p) (unit p*unit l) := by
    refine .allI (.impI ?_)
    simp only [x,y,Syn.shift,subst_data,RawCharacterFractionalLogWeight.subst_data,subst_rowBudget,subst_unit,
      PTm.subst_mul,one,PTm.subst_succ,PTm.subst_zero]
    let sh (w : PTm n) := Syn.shift w
    let Δ := Γ.map Fm.shift
    let i : PTm (n+1) := var 0
    let Κ := lt i (sh X) :: Δ
    have hs' : Δ ⊢[PRAAx] source (sh q) (sh o) (sh c) (sh p) (sh den) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,RetainedPrimePowerEulerLine.subst_source] using hs.shift
    have hc' : Δ ⊢[PRAAx] le (phasePrecisionFloor (sh p)) (sh c) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,subst_phasePrecisionFloor] using hc.shift
    have hB' : Δ ⊢[PRAAx] le (sh X) (unit (sh B)) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,subst_unit] using hB.shift
    have cert : Κ ⊢[PRAAx] clocks (succ i) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den) :=
      Prf.impE hK.allOpen.wk Prf.hyp0
    have near := one_derivative_row (sh q) (sh o) (sh c) (sh l) (sh K) (sh p) (sh a) (sh b)
      (sh u) (sh v) (sh den) (sh X) (sh B) i hs'.wk (Order.shift_one_le hb).wk hc'.wk cert Prf.hyp0 hB'.wk
    have first := convolution_body_at (Γ := Κ) (sh q) (sh o) (sh c) (sh l)
      (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den) i
    have second := RawCharacterFractionalLogWeight.body_at (Γ := Κ) (sh q) (sh o) (sh c) (sh K)
      (sh p) (sh l) (sh a) (sh b) (sh u) (sh v) (sh den) one i hs'.wk.andE₁
    exact distance_congr first.eqSymm second.eqSymm (.eqRefl _) (.eqRefl _) near
  exact distance_congr (convolution_as_hyperbolic_product q o c l K p a b u v den X)
    (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (sum_distance convolutionBody body X x y (rowBudget X B l p) (unit p*unit l)
      (positive_product _ _ (unit_positive p) (unit_positive l)) rows)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVaryingEulerCutoff
