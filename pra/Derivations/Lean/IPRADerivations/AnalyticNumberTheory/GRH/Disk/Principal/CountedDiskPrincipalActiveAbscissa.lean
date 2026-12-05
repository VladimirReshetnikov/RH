import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalMeshBudget
import IPRADerivations.Foundations.EigenvalueBound

/-! The active-column offset is larger than the entire local Gaussian
rounding buffer. This controls the physical real part at every actual
eligible sample, including the first column. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalActiveAbscissa

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr)
open LeanProofs.IPRA.Foundations.EigenvalueBound (le_add_ad)
open ComplexLogarithmRemainder (re normSq scale eval_re_code)
open GaussianRootAlgebra (re_sub re_scale)
open GaussianRationalHorner (represents_rescale represents_congr)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open GaussianRationalMetric (bounded distanceBounded qsub qsub_represents bounded_iff)
open CountedDiskPrincipalBoundaryCoordinates (realNumerator real_from_radius)
open CountedDiskPrincipalClearanceGrid (mesh)
open CountedDiskPrincipalMeshBudget (eligible_query)
open CountedDiskPrincipalReportMargin (separationPrecision)
open CountedDiskPrincipalSourceClearance (clearanceDenominator)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedDiskPrincipalTaylorChart (vertexCenter vertexQuery)
open CountedDiskRetainedTaylorChart (chartPoint)
open GaussianCoefficientNameBounds (unit)
open PrincipalRightGridFormula (denominatorT firstT)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorCoefficientProgram (anchor)
open QuarticTaylorBudgets (anchor_positive)
open RightGridVertexTranslation (vertexNumerator centered_vertex_represents)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-- Real-part projection of the prescribed Gaussian distance, at the
original mesh and raw rational denominators. -/
private theorem cross_bound (J S H i j z c D : PTm n) (hS : Γ ⊢[PRAAx] le one S) (hD : Γ ⊢[PRAAx] le one D)
    (radius : Γ ⊢[PRAAx] bounded z (monus (num 16*anchor J) one) (num 16))
    (near : Γ ⊢[PRAAx] distanceBounded (centeredVertex J S H i j) z c D) :
    let b := rawDen z
    let a := realNumerator (anchor J) z
    Γ ⊢[PRAAx] le (D*(b*i)) (D*(S*a)+c*(S*b)) := by
  intro b a
  let V := vertexNumerator J S H i j
  let G := rawGaussian z
  let W := GaussianRootAlgebra.sub (scale b V) (scale S G)
  let C := centeredVertex J S H i j
  have hb := raw_den_positive (Γ := Γ) z
  have hSB := Common.one_le_mul _ _ hS hb
  have pv := represents_rescale C V S b (centered_vertex_represents J S H i j hS)
  have pz := represents_congr (Γ := Γ) (.eqRefl _) (GaussianRootAlgebra.equal_refl _) (mul_comm b S)
    (represents_rescale z G b S (raw_represents z))
  have rep := qsub_represents C z (scale b V) (scale S G) (S*b) hSB pv pz
  have bound := (bounded_iff (qsub C z) W (S*b) c D hSB hD rep).iffMp near
  let U := zabs (re W)
  have plen : Γ ⊢[PRAAx] le (U*U) (normSq W) := le_add_right _ _
  have scaled : Γ ⊢[PRAAx] le (D*U) (c*(S*b)) := by
    apply Common.le_of_sq_le
    exact le_congr (by ipra_ring) (by ipra_ring)
      (le_trans (mul_le_mul_left (D*D) plen) bound)
  have eq := natEq (real_from_radius (anchor J) (num 16) z (anchor_positive J) (Common.one_le_succ _) radius).andE₂.andE₂
  have absEq : Γ ⊢[PRAAx] U ≐ LeanProofs.IPRA.Probability.Variance.ad (b*i) (S*a) := by
    apply zabs_congr (u := re W) (v := (⟨b*i,S*a⟩ : ZT n))
    rw [re_sub,re_scale,re_scale]
    dsimp only [V,vertexNumerator]
    rw [eval_re_code]
    dsimp only [ZT.toZ,G] at eq ⊢
    ipra_simps
    linear_combination -𝔞 S*eq
  have d := mul_le_mul_left D (le_add_ad (Γ := Γ) (b*i) (S*a))
  have boundAD := le_congr (congrMul (.eqRefl _) absEq) (.eqRefl _) scaled
  exact le_trans (le_congr (.eqRefl _) (by ipra_ring) d)
    (add_le_add_left (D*(S*a)) boundAD)

/-- Every eligible signed sample of an original active report column
has physical real part at least 1/2 + 33/(1024L). -/
theorem active_abscissa (q J L H D i j u : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le one L) (hD : Γ ⊢[PRAAx] le one D)
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hi : Γ ⊢[PRAAx] le (firstT q L H D) i)
    (hj : Γ ⊢[PRAAx] le j (two*(H*denominatorT q L H D))) (hu : Γ ⊢[PRAAx] bounded u one one) :
    let S := denominatorT q L H D
    let M := mesh q J (succ (reportSplitStage q J L)) (clearanceDenominator q J L)
    let B := unit (separationPrecision L)
    let z := chartPoint (vertexCenter J S H j) u
    (Γ ⊢[PRAAx] distanceBounded (vertexQuery S i) u (M+B) (B*M)) →
    (Γ ⊢[PRAAx] le ((num 512*L+num 33)*rawDen z) ((num 1024*L)*realNumerator (anchor J) z)) := by
  intro S M B z near
  let b := rawDen z
  let a := realNumerator (anchor J) z
  have hS := PrincipalRightGridFormula.denominator_positive q L H D hq hL hD
  have meshNear := eligible_query q J L S H i j u hq hL hS hH hj hu near
  have Dpos := Common.one_le_mul _ _ (Common.one_le_succ (Γ := Γ) (num 1023)) hL
  have err := cross_bound J S H i j z (num 31) (num 1024*L) hS Dpos meshNear.andE₁ meshNear.andE₂
  have first : Γ ⊢[PRAAx] (num 8*L+one)*S ≐ (num 16*L)*firstT q L H D := by
    dsimp only [S,denominatorT,firstT]
    ipra_ring
  have edge := le_congr first.eqSymm (.eqRefl _) (mul_le_mul_left (num 16*L) hi)
  have paid : Γ ⊢[PRAAx] le ((num 512*L+num 64)*(S*b)) ((num 1024*L)*(b*i)) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (num 64*b) edge)
  apply Common.mul_cancel_le (c := S) hS
  ipra_le sl (le_trans paid err)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalActiveAbscissa
