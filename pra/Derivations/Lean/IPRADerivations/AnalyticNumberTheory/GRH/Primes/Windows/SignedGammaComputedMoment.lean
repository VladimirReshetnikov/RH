import IPRADerivations.Core.BinderTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaComputedMesh
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaPhysicalJetRows

/-! Refine the original finite-difference run until its signed moment
agrees with the paid physical chart at the requested dyadic precision. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaComputedMoment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianPolynomialForwardDifferenceGridError (rowBound)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalNaturalScale (natScale)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalReciprocal (power qone)
open SignedGammaComputedMesh (fineDenominator fine_denominator_bounds harmonicClock literal_approximation_at
  meshPair meshPairAt mesh_pair_at_input mesh_step_at namedNodes rateFloor stepCap)
open SignedGammaGeometricAmplitudeBound (amplitudeCap)
open SignedGammaGeometricRowPayment (literalRows nodeCount)
open SignedGammaGeometricWeights (geometricGrid)
open SignedGammaLiteralBaseRows (physicalBody)
open SignedGammaMomentBudget (componentMoment)
open SignedGammaMomentJetComparison (momentError)
open SignedGammaPhysicalJetRows (chartRows signed_moment_against_physical_chart)
open SignedGammaPhysicalModelRows (modelBuffer model_buffer_rows)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def errorNumerator (grid : Grid) (H : PTm 1) (fpos fneg : PTm 2) (x a E : PTm n) : PTm n :=
  let N := scalarAt H x
  let K := scalarAt grid.order x
  let U := ap2 (sumF fpos) N x
  let V := ap2 (sumF fneg) N x
  let B := stepCap a
  momentError N K B (amplitudeCap grid H x U) B+
    momentError N K B (amplitudeCap grid H x V) B+pw two K*(one+E)

/-- The dyadic payment and any other required fine floor are chosen
before the rate multiplier or any of the harmonic clocks. -/
def denominator (grid : Grid) (H : PTm 1) (fpos fneg : PTm 2) (x E floor r : PTm n) : PTm n :=
  let S := scalarAt grid.denominator x
  let a := scalarAt grid.scale x
  fineDenominator S a (scalarAt H x) (floor+errorNumerator grid H fpos fneg x a E*unit r)

theorem denominator_bounds (grid : Grid) (H : PTm 1) (fpos fneg : PTm 2) (x E floor r : PTm n) :
    let a := scalarAt grid.scale x
    let S := scalarAt grid.denominator x
    let Q := denominator grid H fpos fneg x E floor r
    Γ ⊢[PRAAx] le one Q ⋏ le (rateFloor S a (scalarAt H x)) Q ⋏ le floor Q ⋏
      le (errorNumerator grid H fpos fneg x a E*unit r) Q := by
  intro a S Q
  let J := errorNumerator grid H fpos fneg x a E*unit r
  have h := fine_denominator_bounds (Γ := Γ) S a (scalarAt H x) (floor+J)
  exact .andI h.andE₁ (.andI h.andE₂.andE₂ (.andI (le_trans (le_add_right _ _) h.andE₂.andE₁)
    (le_trans (le_add_left _ _) h.andE₂.andE₁)))

private theorem error_congr (grid : Grid) (H : PTm 1) (fpos fneg : PTm 2)
    (x y a E : PTm n) (h : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] errorNumerator grid H fpos fneg x a E ≐ errorNumerator grid H fpos fneg y a E := by
  have N := Prf.eqCongr H (fun _ => h)
  have K := Prf.eqCongr grid.order (fun _ => h)
  have up := congrAp2 (sumF fpos) N h
  have un := congrAp2 (sumF fneg) N h
  have amp (U V : PTm n) (hUV : Γ ⊢[PRAAx] U ≐ V) :
      Γ ⊢[PRAAx] amplitudeCap grid H x U ≐ amplitudeCap grid H y V := by
    ipra_congr (amplitudeCap grid H (var 0) (var 1) : PTm 2) with [h, hUV]
  have err (U V : PTm n) (hUV : Γ ⊢[PRAAx] U ≐ V) :
      Γ ⊢[PRAAx] momentError (scalarAt H x) (scalarAt grid.order x) (stepCap a) U (stepCap a) ≐
        momentError (scalarAt H y) (scalarAt grid.order y) (stepCap a) V (stepCap a) := by
    ipra_congr (momentError (var 0) (var 1) (var 2) (var 3) (var 2) : PTm 4)
      with [N, K, .eqRefl _, hUV] using [momentError, pw, scalarAt]
  exact congrAdd (congrAdd (err _ _ (amp _ _ up)) (err _ _ (amp _ _ un)))
    (congrMul (congrAp2 powF K (.eqRefl two)) (.eqRefl _))

/-- At every encoded order, a paid physical comparison of the named
scalar rows suffices for the rescaled original signed integer moment
to agree with the leading coefficient times the factorial. All other
clocks and error payments are supplied by the computed run. -/
theorem moment_at_precision_at (grid : Grid) (H : PTm 1) (fpos fneg : PTm 2)
    (x C E floor r l : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (ha : Γ ⊢[PRAAx] le one (scalarAt grid.scale x))
    (hC : Γ ⊢[PRAAx] length C ≐ succ (scalarAt grid.order x)) :
    let Q := denominator grid H fpos fneg x E floor r
    let p := meshPairAt grid H fpos fneg x Q l
    let y := namedNodes grid H fpos fneg x Q
    let g := geometricGrid grid H
    let z := fstT p
    let N := scalarAt H z
    let K := scalarAt grid.order z
    let R := power (quotient (qsub (sndT p) qone) (radiusPoint one Q)) K
    (Γ ⊢[PRAAx] le (harmonicClock grid H fpos fneg x Q) l) →
    (Γ ⊢[PRAAx] chartRows grid H fpos fneg physicalBody p y C Q E) →
    (Γ ⊢[PRAAx] distanceBounded
      (qmul R (qsub (radiusPoint (componentMoment g fpos N z) one)
        (radiusPoint (componentMoment g fneg N z) one)))
      (natScale (fact K) (entry C zero)) one (unit r)) := by
  intro Q p y g z N K R hl chart
  let a := scalarAt grid.scale x
  let S := scalarAt grid.denominator x
  let D := (two*succ S)*Q
  let T := nodeCount grid p
  let V := literalRows grid H fpos fneg p
  let W := modelBuffer grid H fpos fneg physicalBody p y
  have paid := denominator_bounds (Γ := Γ) grid H fpos fneg x E floor r
  have hQ : Γ ⊢[PRAAx] le one Q := paid.andE₁
  have cut := mesh_step_at grid H fpos fneg x Q l hS ha hQ paid.andE₂.andE₁
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ (positive_product _ _
    (Common.one_le_succ one) (Common.one_le_succ S)) hQ
  have zEq : Γ ⊢[PRAAx] z ≐ x := mesh_pair_at_input grid H fpos fneg x Q l
  have index : Γ ⊢[PRAAx] T ≐ succ (scalarAt grid.order x) :=
    congrSucc (Prf.eqCongr grid.order (fun _ => zEq))
  have actual : Γ ⊢[PRAAx] rowBound V W T one (pw Q (succ (scalarAt grid.order x))) :=
    literal_approximation_at grid H fpos fneg x Q l hS ha hQ paid.andE₂.andE₁ hl
  have literal : Γ ⊢[PRAAx] rowBound V W T one (pw Q T) := by
    ipra_eqSubst (rowBound (Syn.shift V) (Syn.shift W) (Syn.shift T) one (pw (Syn.shift Q) (var 0))) using
      index.eqSymm, actual [pw]
  have md := model_buffer_rows (Γ := Γ) grid H fpos fneg physicalBody p y
  have cmp := signed_moment_against_physical_chart grid H fpos fneg physicalBody p y W C Q
    (stepCap a) (stepCap a) D one E
    hQ hD cut.andE₁ cut.andE₂.andE₂.andE₁ cut.andE₂.andE₁ cut.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
    cut.andE₂.andE₂.andE₂.andE₂.andE₁ (hC.eqTrans index.eqSymm) literal md chart
  have err := error_congr grid H fpos fneg z x a E zEq
  have transport := le_congr (congrMul err.eqSymm (.eqRefl (unit r))) (one_mul Q).eqSymm paid.andE₂.andE₂.andE₂
  exact distance_radius_mono _ _ _ _ _ _ hQ (unit_positive r) transport cmp

theorem moment_at_precision (grid : Grid) (H : PTm 1) (fpos fneg : PTm 2)
    (x C E floor r : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (ha : Γ ⊢[PRAAx] le one (scalarAt grid.scale x))
    (hC : Γ ⊢[PRAAx] length C ≐ succ (scalarAt grid.order x)) :
    let Q := denominator grid H fpos fneg x E floor r
    let p := meshPair grid H fpos fneg x Q
    let y := namedNodes grid H fpos fneg x Q
    let g := geometricGrid grid H
    let z := fstT p
    let N := scalarAt H z
    let K := scalarAt grid.order z
    let R := power (quotient (qsub (sndT p) qone) (radiusPoint one Q)) K
    (Γ ⊢[PRAAx] chartRows grid H fpos fneg physicalBody p y C Q E) →
    (Γ ⊢[PRAAx] distanceBounded
      (qmul R (qsub (radiusPoint (componentMoment g fpos N z) one)
        (radiusPoint (componentMoment g fneg N z) one)))
      (natScale (fact K) (entry C zero)) one (unit r)) :=
  moment_at_precision_at grid H fpos fneg x C E floor r _ hS ha hC (le_refl _)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaComputedMoment
