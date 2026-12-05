import IPRADerivations.Core.BinderTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaExponentialRateBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaPhysicalModelRows

/-! Compute the fine mesh and the exact original rate used by the
signed moment comparison. The harmonic index and cutoff are selected
after the row denominator. All the rate guards use bounds independent
of those two later choices. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaComputedMesh

open_ipra
open LeanProofs.IPRA.Analysis
open CenteredGeometricPrimeMoment (harmonicSlope harmonic_slope_bounds)
open GammaEulerMesh (factorial_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalHorner (positive_product)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalReciprocal (qone)
open PrimeRemainderHarmonicEntryReadback (mesh)
open PrimeRemainderNamedMeshClock (clock)
open Products (fact)
open SignedGammaExponentialRateBounds (multiplier_bounds_of_slope)
open SignedGammaExponentialRateStep (fine_step_lower multiplier_step)
open SignedGammaGeometricRowPayment (baseClock literalRows nodeCount)
open SignedGammaLiteralBaseRows (meshRate physicalBody physicalData)
open SignedGammaLiteralNodeClock (powerClock)
open SignedGammaNamedExponentialRate (cutoff cutoff_positive)
open SignedGammaPhysicalModelRows (modelBuffer row_against_physical_model)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def stepCap (a : PTm n) : PTm n := two*pw a (num 3)

def separationCost (S a : PTm n) : PTm n :=
  (num 3*pw a (num 3)*pw a (num 3))*(two*succ S)

def rateFloor (S a H : PTm n) : PTm n :=
  pw a (num 3)+(separationCost S a+(stepCap a+H*stepCap a))

/-- Allow any independent floor from the chart and moment remainder. -/
def fineDenominator (S a H floor : PTm n) : PTm n := succ (floor+rateFloor S a H)

theorem fine_denominator_bounds (S a H floor : PTm n) :
    let Q := fineDenominator S a H floor
    Γ ⊢[PRAAx] le one Q ⋏ le floor Q ⋏ le (rateFloor S a H) Q := by
  intro Q
  have top : Γ ⊢[PRAAx] le (floor+rateFloor S a H) Q := le_succ_self _
  exact .andI (Common.one_le_succ _)
    (.andI (le_trans (le_add_right _ _) top) (le_trans (le_add_left _ _) top))

def precision (grid : Grid) (H : PTm 1) (fpos fneg : PTm 2) (x Q : PTm n) : PTm n :=
  let U := ap2 (sumF fpos) (scalarAt H x) x
  let V := ap2 (sumF fneg) (scalarAt H x) x
  baseClock grid H (pairT x zero) (num 4) U V (num 3) (pw Q (succ (scalarAt grid.order x)))

def harmonicClock (grid : Grid) (H : PTm 1) (fpos fneg : PTm 2) (x Q : PTm n) : PTm n :=
  clock (scalarAt grid.denominator x) (scalarAt grid.scale x) Q (succ (scalarAt grid.order x))
    (precision grid H fpos fneg x Q)

def meshPairAt (grid : Grid) (H : PTm 1) (fpos fneg : PTm 2) (x Q l : PTm n) : PTm n :=
  let S := scalarAt grid.denominator x
  let a := scalarAt grid.scale x
  let N := succ (scalarAt grid.order x)
  let r := precision grid H fpos fneg x Q
  let L := RationalHarmonicInterval.horizon (succ S) S (mesh l)
  pairT x (meshRate S a Q N l L r)

def meshPair (grid : Grid) (H : PTm 1) (fpos fneg : PTm 2) (x Q : PTm n) : PTm n :=
  meshPairAt grid H fpos fneg x Q (harmonicClock grid H fpos fneg x Q)

def namedNodes (grid : Grid) (H : PTm 1) (fpos fneg : PTm 2) (x Q : PTm n) : PTm n :=
  physicalData (scalarAt grid.denominator x) (scalarAt grid.scale x) Q (succ (scalarAt grid.order x))
    (precision grid H fpos fneg x Q)

theorem mesh_pair_at_input (grid : Grid) (H : PTm 1) (fpos fneg : PTm 2) (x Q l : PTm n) :
    Γ ⊢[PRAAx] fstT (meshPairAt grid H fpos fneg x Q l) ≐ x :=
  fst_pair x _

theorem mesh_pair_input (grid : Grid) (H : PTm 1) (fpos fneg : PTm 2) (x Q : PTm n) :
    Γ ⊢[PRAAx] fstT (meshPair grid H fpos fneg x Q) ≐ x :=
  mesh_pair_at_input grid H fpos fneg x Q _

/-- The actual clipped samples and the packed named finite series
share the row precision Q^(K+1), with numerator one. -/
theorem literal_approximation_at (grid : Grid) (H : PTm 1) (fpos fneg : PTm 2) (x Q l : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (ha : Γ ⊢[PRAAx] le one (scalarAt grid.scale x))
    (hQ : Γ ⊢[PRAAx] le one Q)
    (hFine : Γ ⊢[PRAAx] le (rateFloor (scalarAt grid.denominator x) (scalarAt grid.scale x) (scalarAt H x)) Q)
    (hl : Γ ⊢[PRAAx] le (harmonicClock grid H fpos fneg x Q) l) :
    let p := meshPairAt grid H fpos fneg x Q l
    let y := namedNodes grid H fpos fneg x Q
    Γ ⊢[PRAAx] GaussianPolynomialForwardDifferenceGridError.rowBound
      (literalRows grid H fpos fneg p) (modelBuffer grid H fpos fneg physicalBody p y)
      (nodeCount grid p) one (pw Q (succ (scalarAt grid.order x))) := by
  intro p y
  have cubic : Γ ⊢[PRAAx] le (pw (scalarAt grid.scale x) (num 3)) Q :=
    le_trans (le_add_right _ _) hFine
  exact row_against_physical_model grid H fpos fneg x Q _ _ _ hS ha hQ
    (pw_one_le hQ _) cubic (le_refl _) hl

theorem literal_approximation (grid : Grid) (H : PTm 1) (fpos fneg : PTm 2) (x Q : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (ha : Γ ⊢[PRAAx] le one (scalarAt grid.scale x))
    (hQ : Γ ⊢[PRAAx] le one Q)
    (hFine : Γ ⊢[PRAAx] le (rateFloor (scalarAt grid.denominator x) (scalarAt grid.scale x) (scalarAt H x)) Q) :
    let p := meshPair grid H fpos fneg x Q
    let y := namedNodes grid H fpos fneg x Q
    Γ ⊢[PRAAx] GaussianPolynomialForwardDifferenceGridError.rowBound
      (literalRows grid H fpos fneg p) (modelBuffer grid H fpos fneg physicalBody p y)
      (nodeCount grid p) one (pw Q (succ (scalarAt grid.order x))) :=
  literal_approximation_at grid H fpos fneg x Q _ hS ha hQ hFine (le_refl _)

private def stepGuard (u a S Q : PTm n) : Fm PTm n :=
  let h := radiusPoint one Q
  let v := quotient (qsub u qone) h
  bounded u one one ⋏ distanceBounded u qone (stepCap a) Q ⋏
    lower (qsub u qone) one ((two*succ S)*Q) ⋏
    lower v one (two*succ S) ⋏ bounded v (stepCap a) one

ipra_subst stepCap
ipra_subst stepGuard

/-- The computed finite multiplier supplies both apartness bounds and
the step size estimate. Its quotient has the same upper bound for
all refinements, and its denominator for the lower bound uses S alone. -/
theorem mesh_step_at (grid : Grid) (H : PTm 1) (fpos fneg : PTm 2) (x Q l : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (ha : Γ ⊢[PRAAx] le one (scalarAt grid.scale x))
    (hQ : Γ ⊢[PRAAx] le one Q)
    (hFine : Γ ⊢[PRAAx] le (rateFloor (scalarAt grid.denominator x) (scalarAt grid.scale x) (scalarAt H x)) Q) :
    let p := meshPairAt grid H fpos fneg x Q l
    let S := scalarAt grid.denominator x
    let a := scalarAt grid.scale x
    let h := radiusPoint one Q
    let u := sndT p
    let v := quotient (qsub u qone) h
    Γ ⊢[PRAAx] bounded u one one ⋏ distanceBounded u qone (stepCap a) Q ⋏
      lower (qsub u qone) one ((two*succ S)*Q) ⋏
      lower v one (two*succ S) ⋏ bounded v (stepCap a) one ⋏
      le (scalarAt H (fstT p)*stepCap a) Q ⋏ GaussianNameReciprocal.lower h Q := by
  intro p S a h u v
  let N := succ (scalarAt grid.order x)
  let M := pw a (num 3)
  let r := precision grid H fpos fneg x Q
  let L := RationalHarmonicInterval.horizon (succ S) S (mesh l)
  let A := harmonicSlope a S (mesh l) L
  let k := cutoff A (clock S a Q N r+powerClock A N r)
  let rate := meshRate S a Q N l L r
  have hM := GammaEulerConstantName.mesh_positive (Γ := Γ) (GaussianHarmonicLogarithmName.clock l)
  have hL : Γ ⊢[PRAAx] le (mesh l*succ S) L :=
    mul_le_mul_left (mesh l) (le_add_right (succ S) S)
  let D := separationCost S a
  let Z := stepCap a+scalarAt H x*stepCap a
  have inside : Γ ⊢[PRAAx] le (D+Z) Q := le_trans (le_add_left (D+Z) M) hFine
  have sep : Γ ⊢[PRAAx] le D Q := le_trans (le_add_right D Z) inside
  have inner : Γ ⊢[PRAAx] le Z Q := le_trans (le_add_left Z D) inside
  have capFine : Γ ⊢[PRAAx] le (stepCap a) Q := le_trans (le_add_right _ _) inner
  have small : Γ ⊢[PRAAx] le M Q := le_trans
    (le_congr (.eqRefl M) (by show Γ ⊢[PRAAx] M+M ≐ two*M; ipra_ring) (le_add_right M M)) capFine
  have kPos := cutoff_positive (Γ := Γ) A (clock S a Q N r+powerClock A N r)
  have apart := multiplier_bounds_of_slope a S (mesh l) L Q k ha hS hM hL hQ kPos sep
  have aCap : Γ ⊢[PRAAx] le A (M*fact L) :=
    le_trans (le_congr (one_mul A) (.eqRefl _) (mul_le_mul_right A hS))
      (harmonic_slope_bounds a S (mesh l) L hM hL).andE₂
  have near := multiplier_step A (fact L) Q M k (factorial_positive L) hQ aCap small kPos
  have rates : Γ ⊢[PRAAx] stepGuard rate a S Q :=
    .andI near.andE₁ (.andI near.andE₂.andE₁ apart)
  have guards : Γ ⊢[PRAAx] stepGuard u a S Q := by
    change Γ ⊢[PRAAx] stepGuard (sndT (pairT x rate)) a S Q
    ipra_eqSubst (stepGuard (var 0) (Syn.shift a) (Syn.shift S) (Syn.shift Q)) using
      (snd_pair x rate).eqSymm, rates
  have horiz : Γ ⊢[PRAAx] le (scalarAt H x*stepCap a) Q :=
    le_trans (le_add_left _ _) inner
  have head : Γ ⊢[PRAAx] scalarAt H x ≐ scalarAt H (fstT p) :=
    Prf.eqCongr H (fun _ => (mesh_pair_at_input grid H fpos fneg x Q l).eqSymm)
  exact .andI guards.andE₁ (.andI guards.andE₂.andE₁ (.andI guards.andE₂.andE₂.andE₁
    (.andI guards.andE₂.andE₂.andE₂.andE₁ (.andI guards.andE₂.andE₂.andE₂.andE₂
      (.andI (le_congr (congrMul head (.eqRefl _)) (.eqRefl Q) horiz) (fine_step_lower Q hQ))))))

theorem mesh_step (grid : Grid) (H : PTm 1) (fpos fneg : PTm 2) (x Q : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (ha : Γ ⊢[PRAAx] le one (scalarAt grid.scale x))
    (hQ : Γ ⊢[PRAAx] le one Q)
    (hFine : Γ ⊢[PRAAx] le (rateFloor (scalarAt grid.denominator x) (scalarAt grid.scale x) (scalarAt H x)) Q) :
    let p := meshPair grid H fpos fneg x Q
    let S := scalarAt grid.denominator x
    let a := scalarAt grid.scale x
    let h := radiusPoint one Q
    let u := sndT p
    let v := quotient (qsub u qone) h
    Γ ⊢[PRAAx] bounded u one one ⋏ distanceBounded u qone (stepCap a) Q ⋏
      lower (qsub u qone) one ((two*succ S)*Q) ⋏
      lower v one (two*succ S) ⋏ bounded v (stepCap a) one ⋏
      le (scalarAt H (fstT p)*stepCap a) Q ⋏ GaussianNameReciprocal.lower h Q :=
  mesh_step_at grid H fpos fneg x Q _ hS ha hQ hFine

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaComputedMesh
