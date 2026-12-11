import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerExponentCut
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerLeftAbsorption
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerLeftOrder
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-!
# The rows of the head table against the kernel, left of the line `Re w = X/Us`

Notation: the kernel is `Q = kernelTable p l d (circleCutoff p l d T)`, `R = circleRadius p l d`,
`κ = (p + 2·d)/d`, `λ = l/d`; `w` is a point of the unit circle and `z = c + w/X`.

`shallow X Us w` is the inequality `Re w < X/Us` with cleared denominators. It is the complement of
`PrimeWindowTowerTransferVertex.deepRight X Us w`, and it holds in particular if `Re w ≤ 0`
(`shallow_of_left`).

For `A/F ≥ 0` let `h = -((A/F)·(w/X))`, the exponent of `t^(-(z - c))` if `A/F = log t`.

* `left_gap`: if `Re w ≤ 0` and `(A/F) ≤ λ·X + X/d + 2`, then `h + h̄ + ρ ≤ 0`, where `ρ` is twice
  the real part of the exponent of the kernel.
* `strip_gap`: the same if `0 ≤ Re w < X/Us`, `4·κ ≤ X`, `λ·X ≤ B` and `B + X² ≤ 2·Us`. On the strip
  the kernel has the exponent `ρ ≤ 0` itself, and the factor `t^(-(z - c))` is at most one.
* `fraction_absorbed`: `|S_i(h)·Q(w)| ≤ 2` for every `w` with `shallow X Us w`, under both groups of
  inequalities.
* `kernel_shallow`: `|Q(w)| ≤ 2` (the case `h = 0`).
* `row_absorbed`: `|S_i(-log t·(z - c))·Q(w)| ≤ 2` for `1 ≤ t ≤ L ≤ 2^B`, where `log t` is the
  sampled logarithm of the head table at an arbitrary mesh `jm`, if `l = ⌊d·log L/X⌋` in the sense
  of the two inequalities `shift_top_le`, `shift_top_next`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerLeftRows

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianGammaCanonicalTailExponential (scalar_zero_point)
open GaussianRationalConjugation (point point_bound)
open GaussianRationalExponentialTail (lastIndex)
open GaussianRationalHorner (evaluate qadd qmul qzero)
open GaussianRationalL1 (rawDen)
open GaussianRationalMetric (bounded qnegative qsub)
open GaussianRationalPolynomialExponential (scalarSum)
open GaussianRationalPowerDifference (bounded_sum_one)
open GaussianRationalReciprocal (bounded_negative bounded_product_one)
open QuarticTaylorCoefficientProgram (negativeLog)
open PrimeRemainderCauchyScaledCircle (unitCircle)
open PrimeWindowTowerContourFunction (circlePoint)
open PrimeWindowTowerExponentOrder (nonneg_of_eq)
open PrimeWindowTowerExponentReading
open PrimeWindowTowerKernel (kernelTable)
open PrimeWindowTowerKernelCircle (circleCap circleCutoff circleRadius unit_bounded unit_product)
open PrimeWindowTowerKernelSquare (kernelCap)
open PrimeWindowTowerLeftAbsorption (exponential_absorbed)
open PrimeWindowTowerLeftOrder
open PrimeWindowTowerTransferRounding (circleDen re_lower re_upper reNeg rePos)
open QuadraticRightBoxGrid (centeredVertex)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-! ## The region -/

/-- `Re w < X/Us`, with cleared denominators. -/
def shallow (X Us w : PTm n) : Fm PTm n := lt (Us*rePos w) (circleDen X w+Us*reNeg w)

ipra_subst shallow [rePos, reNeg, circleDen, GaussianRationalL1.rawGaussian]

/-- The left half plane lies in the region. -/
theorem shallow_of_left (X Us w : PTm n) (hX : Γ ⊢[PRAAx] le one X)
    (left : Γ ⊢[PRAAx] le (rePos w) (reNeg w)) : Γ ⊢[PRAAx] shallow X Us w := by
  have pos := PrimeWindowTowerTransferRounding.circle_den_positive X w hX
  change Γ ⊢[PRAAx] le (succ (Us*rePos w)) (circleDen X w+Us*reNeg w)
  ipra_le sl pos+𝔞 Us*sl left

/-! ## The two inequalities -/

section Gap

variable (p l d X w A F : PTm n)

private theorem radius_value :
    𝔞 (circleRadius p l d) = 2*(4*𝔞 p+6*𝔞 d+𝔞 l) := by
  change 𝔞 ((num 4*p+num 6*d+l)+(num 4*p+num 6*d+l)) = _
  ipra_simps
  ring

/-- **The left half circle.** -/
theorem left_gap (hd : Γ ⊢[PRAAx] le one d) (hX : Γ ⊢[PRAAx] le two X)
    (hu : Γ ⊢[PRAAx] unitCircle w) (left : Γ ⊢[PRAAx] le (rePos w) (reNeg w))
    (near : Γ ⊢[PRAAx] le (d*A) (F*(succ l*X+two*d))) :
    Nonneg Γ (orderGap Γ p l d X w A F) ∧
    Nonneg Γ (𝔞 (circleRadius p l d)*(𝔞 F*𝔞 X*𝔞 d*𝔞 (rawDen w)^2)-orderGap Γ p l d X w A F) := by
  have low := re_lower w hu
  have eσ : 𝔞 (rePos w)-𝔞 (reNeg w) = -sl left := by rw [sl_def]; ring
  have eτ : 𝔞 (rawDen w) = sl left+sl low := by rw [sl_def, sl_def]; ipra_simps; ring
  have eX : 𝔞 X = sl hX+2 := by rw [sl_def]; ipra_simps; ring
  have ed : 𝔞 d = sl hd+1 := by rw [sl_def]; ipra_simps; ring
  have eN : 𝔞 d*𝔞 A = 𝔞 F*((𝔞 l+1)*𝔞 X+2*𝔞 d)-sl near := by rw [sl_def]; ipra_simps; ring
  constructor
  · refine nonneg_of_eq (z := 4*sl left*𝔞 F*𝔞 X*(𝔞 p+2*𝔞 d)*sl low+
      2*sl left*𝔞 (rawDen w)*sl near+
      2*𝔞 (rawDen w)*𝔞 F*(sl low*(𝔞 X+2*𝔞 d)+𝔞 (rawDen w)*(𝔞 X*sl hd+𝔞 d*sl hX))) ?_ ?_
    · unfold orderGap
      rw [eσ]
      linear_combination (-(2*sl left*𝔞 (rawDen w)))*eN+
        (4*sl left*𝔞 F*𝔞 X*(𝔞 p+2*𝔞 d)+2*𝔞 (rawDen w)*𝔞 F*(𝔞 X+2*𝔞 d))*eτ+
        2*𝔞 (rawDen w)^2*𝔞 F*𝔞 X*ed+2*𝔞 (rawDen w)^2*𝔞 F*𝔞 d*eX
    · ipra_nonneg
  · refine nonneg_of_eq (z := 𝔞 F*𝔞 X*(2*𝔞 l*𝔞 (rawDen w)*(sl hd*𝔞 (rawDen w)+sl low)+
        8*𝔞 d*(𝔞 (rawDen w)*sl low+sl left^2)+12*𝔞 d*𝔞 (rawDen w)^2*sl hd+
        4*𝔞 p*(𝔞 (rawDen w)*sl low+sl left^2)+4*𝔞 p*𝔞 (rawDen w)^2*(2*sl hd+1))+
      2*sl left*𝔞 A*𝔞 (rawDen w)*𝔞 d) ?_ ?_
    · unfold orderGap
      rw [eσ, radius_value]
      linear_combination
        (𝔞 F*𝔞 X*(2*𝔞 l*𝔞 (rawDen w)+(8*𝔞 d+4*𝔞 p)*𝔞 (rawDen w)))*eτ+
        𝔞 F*𝔞 X*𝔞 (rawDen w)^2*(2*𝔞 l+12*𝔞 d+8*𝔞 p)*ed
    · ipra_nonneg

/-- The kernel on the strip: `(κ·s + (2·κ + λ))·s ≤ 4` at `s = 2·σ/D`. -/
theorem strip_kernel (Us B σ D : PTm n) (hUs : Γ ⊢[PRAAx] le one Us)
    (hσ : Γ ⊢[PRAAx] le σ D) (strip : Γ ⊢[PRAAx] le (Us*σ) (X*D))
    (curvature : Γ ⊢[PRAAx] le (num 4*(p+two*d)) (X*d)) (shift : Γ ⊢[PRAAx] le (l*X) (d*B))
    (wide : Γ ⊢[PRAAx] le (B+X*X) (two*Us)) :
    Γ ⊢[PRAAx] le (num 4*(σ*((p+two*d)*(σ+D)))+two*(σ*(D*l))) (num 4*(d*(D*D))) := by
  apply Common.mul_cancel_le hUs
  ipra_le 2*𝔞 d*𝔞 D^2*sl wide+2*𝔞 D^2*sl shift+
    𝔞 X*𝔞 D*(sl curvature*(𝔞 σ+𝔞 D)+𝔞 X*𝔞 d*sl hσ)+
    sl strip*(4*(𝔞 p+2*𝔞 d)*(𝔞 σ+𝔞 D)+2*𝔞 D*𝔞 l)

/-- **The strip.** -/
theorem strip_gap (Us B : PTm n) (hX : Γ ⊢[PRAAx] le one X)
    (hUs : Γ ⊢[PRAAx] le one Us) (hu : Γ ⊢[PRAAx] unitCircle w)
    (right : Γ ⊢[PRAAx] le (reNeg w) (rePos w)) (strip : Γ ⊢[PRAAx] shallow X Us w)
    (curvature : Γ ⊢[PRAAx] le (num 4*(p+two*d)) (X*d)) (shift : Γ ⊢[PRAAx] le (l*X) (d*B))
    (wide : Γ ⊢[PRAAx] le (B+X*X) (two*Us)) (top : Γ ⊢[PRAAx] le A (B*F))
    (radius : Γ ⊢[PRAAx] le (two*B+num 4) (circleRadius p l d)) :
    Nonneg Γ (orderGap Γ p l d X w A F) ∧
    Nonneg Γ (𝔞 (circleRadius p l d)*(𝔞 F*𝔞 X*𝔞 d*𝔞 (rawDen w)^2)-orderGap Γ p l d X w A F) := by
  let σ := monus (rePos w) (reNeg w)
  let D := rawDen w
  have split : Γ ⊢[PRAAx] rePos w ≐ reNeg w+σ := eq_add_of_le right
  have e := natEq split
  have eσ : 𝔞 (rePos w)-𝔞 (reNeg w) = 𝔞 σ := by simp only [Q.mk_add, map_add] at e; linear_combination e
  have up := re_upper w hu
  have hσ : Γ ⊢[PRAAx] le σ D := by ipra_le sl up with e
  have hs : Γ ⊢[PRAAx] le (Us*σ) (X*D) := by
    have strip' : Γ ⊢[PRAAx] le (succ (Us*rePos w)) (X*rawDen w+Us*reNeg w) := strip
    ipra_le sl strip'+1 with 𝔞 Us*e
  have ker := strip_kernel p l d X Us B σ D hUs hσ hs curvature shift wide
  have eK : 4*𝔞 d*𝔞 D^2 = 4*(𝔞 σ*((𝔞 p+2*𝔞 d)*(𝔞 σ+𝔞 D)))+2*(𝔞 σ*(𝔞 D*𝔞 l))+sl ker := by
    rw [sl_def]; ipra_simps; ring
  have eR : 𝔞 (circleRadius p l d) = 2*𝔞 B+4+sl radius := by rw [sl_def]; ipra_simps; ring
  have eT : 𝔞 A = 𝔞 B*𝔞 F-sl top := by rw [sl_def]; ipra_simps; ring
  have eX : 𝔞 X = sl hX+1 := by rw [sl_def]; ipra_simps; ring
  have eS : 𝔞 D = 𝔞 σ+sl hσ := by rw [sl_def]; ring
  constructor
  · refine nonneg_of_eq (z := 2*𝔞 σ*𝔞 A*𝔞 d*𝔞 D+𝔞 F*𝔞 X*sl ker) ?_ ?_
    · unfold orderGap
      rw [eσ]
      linear_combination 𝔞 F*𝔞 X*eK
    · ipra_nonneg
  · refine nonneg_of_eq (z := 𝔞 F*𝔞 X*𝔞 d*𝔞 D^2*sl radius+
      2*𝔞 d*𝔞 D*(sl top*𝔞 X*𝔞 D+𝔞 A*(sl hX*𝔞 D+sl hσ))+
      𝔞 F*𝔞 X*(4*(𝔞 σ*((𝔞 p+2*𝔞 d)*(𝔞 σ+𝔞 D)))+2*(𝔞 σ*(𝔞 D*𝔞 l)))) ?_ ?_
    · unfold orderGap
      rw [eσ, eR]
      linear_combination (-(2*𝔞 d*𝔞 D^2*𝔞 X))*eT+2*𝔞 d*𝔞 D^2*𝔞 A*eX+2*𝔞 d*𝔞 D*𝔞 A*eS
    · ipra_nonneg

end Gap

/-! ## Absorption -/

section Absorption

variable (p l d T X w Us B : PTm n)

/-- **A finite exponential absorbed by the kernel left of the line `Re w = X/Us`.** -/
theorem fraction_absorbed (A F h i : PTm n) (hd : Γ ⊢[PRAAx] le one d) (hX : Γ ⊢[PRAAx] le two X)
    (hUs : Γ ⊢[PRAAx] le one Us) (hF : Γ ⊢[PRAAx] le one F)
    (hu : Γ ⊢[PRAAx] unitCircle w) (side : Γ ⊢[PRAAx] shallow X Us w)
    (e : Γ ⊢[PRAAx] h ≐ qnegative (qmul (radiusPoint A F) (qmul (radiusPoint one X) w)))
    (near : Γ ⊢[PRAAx] le (d*A) (F*(succ l*X+two*d))) (top : Γ ⊢[PRAAx] le A (B*F))
    (curvature : Γ ⊢[PRAAx] le (num 4*(p+two*d)) (X*d)) (shift : Γ ⊢[PRAAx] le (l*X) (d*B))
    (wide : Γ ⊢[PRAAx] le (B+X*X) (two*Us))
    (radius : Γ ⊢[PRAAx] le (two*B+num 4) (circleRadius p l d))
    (hi : Γ ⊢[PRAAx] le (lastIndex (circleRadius p l d) T) i)
    (pay : Γ ⊢[PRAAx]
      le ((kernelCap p l d*kernelCap p l d)*
            ((one*num 4+pw (num 3) (circleRadius p l d)*num 4)+one)+(circleCap p l d+one))
        (pw two T)) :
    Γ ⊢[PRAAx] bounded
      (qmul (scalarSum h i) (evaluate (kernelTable p l d (circleCutoff p l d T)) w)) two one := by
  let R := circleRadius p l d
  have hX1 : Γ ⊢[PRAAx] le one X := le_trans Common.one_le_two hX
  have unit := unit_product w hu
  have bw := unit_bounded w unit
  have b₁ : Γ ⊢[PRAAx] bounded (radiusPoint A F) B one := by ipra_radius_mono (radius_bounded A F hF) with [top]
  have b₂ : Γ ⊢[PRAAx] bounded (radiusPoint one X) one one := by ipra_radius_mono (radius_bounded one X hX1)
  have bh : Γ ⊢[PRAAx] bounded h B one := by
    ipra_bound_congr (bounded_negative _ _ one (le_refl one) (bounded_product_one b₁ (bounded_product_one b₂ bw)))
      with [e]
  have bx : Γ ⊢[PRAAx] bounded (qadd h (point h)) (B+B) one :=
    bounded_sum_one bh (point_bound _ _ one (le_refl one) bh)
  have bhR : Γ ⊢[PRAAx] bounded h R one := by ipra_radius_mono bh with [radius]
  have bxR : Γ ⊢[PRAAx] bounded (qadd h (point h)) R one := by ipra_radius_mono bx with [radius]
  ipra_rcases le_total (rePos w) (reNeg w) as hle | hge with *
  · obtain ⟨o₁, o₂⟩ := left_gap p l d X w A F hd hX hu hle near
    obtain ⟨hz, hneg⟩ := sum_conditions p l d X w A F h hd hX1 hF e o₁ o₂
    exact exponential_absorbed p l d T w h i hd unit bhR hi bxR hz hneg pay
  · obtain ⟨o₁, o₂⟩ := strip_gap p l d X w A F Us B hX1 hUs hu hge side curvature shift wide top radius
    obtain ⟨hz, hneg⟩ := sum_conditions p l d X w A F h hd hX1 hF e o₁ o₂
    exact exponential_absorbed p l d T w h i hd unit bhR hi bxR hz hneg pay

/-- `(-1)·x·y = -(x·y)`. -/
private theorem negative_product (x y : PTm n) :
    Γ ⊢[PRAAx] qmul (qmul (GaussianRationalHorner.ofGaussian
        (ComplexLogarithmRemainder.code ⟨zero,one⟩ (ZT.ofNat zero)) one) x) y ≐
      qnegative (qmul x y) := by ipra_gauss_eq

/-- `0 = -((0/1)·y)`. -/
private theorem zero_product (y : PTm n) :
    Γ ⊢[PRAAx] qzero ≐ qnegative (qmul (radiusPoint zero one) y) := by ipra_gauss_eq

/-- **The kernel left of the line `Re w = X/Us`.** -/
theorem kernel_shallow (hd : Γ ⊢[PRAAx] le one d) (hX : Γ ⊢[PRAAx] le two X)
    (hUs : Γ ⊢[PRAAx] le one Us) (hu : Γ ⊢[PRAAx] unitCircle w)
    (side : Γ ⊢[PRAAx] shallow X Us w)
    (curvature : Γ ⊢[PRAAx] le (num 4*(p+two*d)) (X*d)) (shift : Γ ⊢[PRAAx] le (l*X) (d*B))
    (wide : Γ ⊢[PRAAx] le (B+X*X) (two*Us))
    (radius : Γ ⊢[PRAAx] le (two*B+num 4) (circleRadius p l d))
    (pay : Γ ⊢[PRAAx]
      le ((kernelCap p l d*kernelCap p l d)*
            ((one*num 4+pw (num 3) (circleRadius p l d)*num 4)+one)+(circleCap p l d+one))
        (pw two T)) :
    Γ ⊢[PRAAx] bounded (evaluate (kernelTable p l d (circleCutoff p l d T)) w) two one := by
  let i := lastIndex (circleRadius p l d) T
  let Z := evaluate (kernelTable p l d (circleCutoff p l d T)) w
  have h := fraction_absorbed p l d T X w Us B zero one qzero i hd hX hUs (le_refl one) hu side
    (zero_product _) (by ipra_le!) (zero_le _) curvature shift wide radius (le_refl _) pay
  have h1 : Γ ⊢[PRAAx] qmul (scalarSum qzero i) Z ≐ Z := by
    have _hc : Γ ⊢[PRAAx] GaussianRationalHorner.canonical Z := GaussianRationalHorner.horner_canonical _ _ _
    ipra_gauss_eq with [scalar_zero_point i, _hc]
  ipra_bound_congr h with [h1]

/-- **One row of the head table left of the line `Re w = X/Us`.** The logarithm of the row is
sampled at the mesh `jm`, the logarithm in the parameter `l` at the stage `c₀`. -/
theorem row_absorbed (J jm c₀ t L i : PTm n) (hd : Γ ⊢[PRAAx] le one d) (hX : Γ ⊢[PRAAx] le two X)
    (hUs : Γ ⊢[PRAAx] le one Us) (hu : Γ ⊢[PRAAx] unitCircle w)
    (side : Γ ⊢[PRAAx] shallow X Us w)
    (ht : Γ ⊢[PRAAx] le one t) (htL : Γ ⊢[PRAAx] le t L) (hLB : Γ ⊢[PRAAx] le L (pw two B))
    (next : Γ ⊢[PRAAx] le (d*logTop c₀ L) (succ l*(X*logBottom c₀ L)))
    (curvature : Γ ⊢[PRAAx] le (num 4*(p+two*d)) (X*d)) (shift : Γ ⊢[PRAAx] le (l*X) (d*B))
    (wide : Γ ⊢[PRAAx] le (B+X*X) (two*Us))
    (radius : Γ ⊢[PRAAx] le (two*B+num 4) (circleRadius p l d))
    (hi : Γ ⊢[PRAAx] le (lastIndex (circleRadius p l d) T) i)
    (pay : Γ ⊢[PRAAx]
      le ((kernelCap p l d*kernelCap p l d)*
            ((one*num 4+pw (num 3) (circleRadius p l d)*num 4)+one)+(circleCap p l d+one))
        (pw two T)) :
    Γ ⊢[PRAAx] bounded
      (qmul
        (scalarSum
          (qmul (negativeLog jm t)
            (qsub (circlePoint J X w) (centeredVertex J one zero one zero))) i)
        (evaluate (kernelTable p l d (circleCutoff p l d T)) w)) two one := by
  let A := logTop jm t
  let F := logBottom jm t
  have hL : Γ ⊢[PRAAx] le one L := le_trans ht htL
  have e : Γ ⊢[PRAAx]
      qmul (negativeLog jm t) (qsub (circlePoint J X w) (centeredVertex J one zero one zero)) ≐
        qnegative (qmul (radiusPoint A F) (qmul (radiusPoint one X) w)) := by
    unfold negativeLog circlePoint
    ipra_gauss_eq with [log_reading jm t ht]
  have mono := log_monotone jm t L ht htL
  have stage := log_restage jm c₀ L hL
  have hc := log_bottom_positive (Γ := Γ) jm L
  have h₀ := log_bottom_positive (Γ := Γ) c₀ L
  have near : Γ ⊢[PRAAx] le (d*A) (F*(succ l*X+two*d)) := by
    apply Common.mul_cancel_le (by ipra_pos [h₀, hc] : Γ ⊢[PRAAx] le one (logBottom c₀ L*logBottom jm L))
    ipra_le 𝔞 d*𝔞 (logBottom c₀ L)*sl mono+𝔞 d*𝔞 F*sl stage+𝔞 F*𝔞 (logBottom jm L)*sl next
  exact fraction_absorbed p l d T X w Us B A F _ i hd hX hUs (log_bottom_positive jm t) hu side e near
    (log_top_le jm t B (le_trans htL hLB)) curvature shift wide radius hi pay

end Absorption

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerLeftRows
