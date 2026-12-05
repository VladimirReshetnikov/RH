import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.CenteredGeometricPrimeModelGuard
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaComputedMesh
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaNormalizedErrorPayment
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaNormalizedPhysicalRows
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaSharpPhysicalStep
import IPRADerivations.Core.BinderTactics

/-! Apply the normalized physical row receiver to the original signed
centered moment with the independent fine floor. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CenteredGeometricPrimeNormalizedMoment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CenteredGeometricPrimeModelGuard
  (scaledDenominator scaledNormalizer scaled_denominator_positive scaled_normalizer_fractional_bound scaled_normalizer_unit_of_order)
open CenteredGeometricPrimeMoment (Data negativeMoment positiveMoment)
open CenteredGeometricPrimeSource (original_source_bounds original_source_moments sourceNeg sourcePos)
open GaussianDominantPairAlgebra (radiusPoint radius_congr)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianPolynomialForwardDifferenceGrid (samples)
open GaussianPolynomialForwardDifferenceGridError (rowBound)
open GaussianRationalHorner (positive_product qmul qzero)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalNaturalScale (natScale)
open GaussianRationalPowerDifference (budget subst_budget)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalReciprocal (bound_congr power qone reciprocal)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open PrimeRemainderHarmonicEntryReadback (mesh)
open SignedGammaComputedMesh (harmonicClock meshPairAt mesh_pair_at_input namedNodes precision)
open SignedGammaGeometricAmplitudeBound (amplitudeCap sourceBound subst_sourceBound)
open SignedGammaGeometricRowPayment (literalRows nodeCount)
open SignedGammaGeometricTotalAmplitude (totalAmplitude)
open SignedGammaGeometricWeights (geometricGrid)
open SignedGammaLiteralBaseRows (meshRate physicalBody)
open SignedGammaMomentBudget (componentMoment)
open SignedGammaNormalizedErrorPayment (kernelCost normalized_chart_payment)
open SignedGammaNormalizedMoment (moment_against_normalized_chart moment_against_normalized_chart_total_weight scaledRows)
open SignedGammaNormalizedPhysicalRows (normalizedChartRows normalized_literal_rows_against_chart)
open SignedGammaPhysicalModelRows (modelBuffer model_buffer_rows row_against_physical_model)
open SignedGammaSharpPhysicalStep (fineFloor independent_step)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem fine_floor_cubic (a T Q : PTm n) (ha : Γ ⊢[PRAAx] le one a)
    (hf : Γ ⊢[PRAAx] le (fineFloor a T) Q) : Γ ⊢[PRAAx] le (pw a (num 3)) Q := by
  let M := pw a (num 3)
  have hM : Γ ⊢[PRAAx] le one M := pw_one_le ha (num 3)
  have h4 : Γ ⊢[PRAAx] le one (two*two) := positive_product _ _ (Common.one_le_succ one) (Common.one_le_succ one)
  have more : Γ ⊢[PRAAx] le one (num 3*M*(two*two)) :=
    positive_product _ _ (positive_product _ _ (Common.one_le_succ two) hM) h4
  have first : Γ ⊢[PRAAx] le M ((num 3*M*M)*(two*two)) :=
    le_congr (Common.mul_one_right M) (by ipra_ring) (mul_le_mul_left M more)
  exact le_trans first (le_trans (le_add_right _ _) hf)

private theorem component_congr (grid : Grid) (f : PTm 2) {N M x y : PTm n}
    (hN : Γ ⊢[PRAAx] N ≐ M) (hxy : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] componentMoment grid f N x ≐ componentMoment grid f M y :=
  congrAp2 (sumF _) hN hxy

private theorem source_bound_transport (f : PTm 2) {N T x y C : PTm n}
    (h : Γ ⊢[PRAAx] sourceBound f N x C) (hN : Γ ⊢[PRAAx] N ≐ T) (hxy : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] sourceBound f T y C := by
  have result := Prf.eqSubst (Ax := PRAAx) (Γ := Γ) (sourceBound f (var 0) (var 1) (var 2) : Fm PTm 3)
    ![N,x,C] ![T,y,C] (fun i => by fin_cases i; exact hN; exact hxy; exact .eqRefl C)
    (by simpa only [subst_sourceBound,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] using h)
  simpa only [subst_sourceBound,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] using result

private theorem amplitude_cap_congr (grid : Grid) (H : PTm 1) (C : PTm n) {x y : PTm n}
    (hxy : Γ ⊢[PRAAx] x ≐ y) : Γ ⊢[PRAAx] amplitudeCap grid H x C ≐ amplitudeCap grid H y C := by
  have scalar (f : PTm 1) : Γ ⊢[PRAAx] scalarAt f x ≐ scalarAt f y := Prf.eqCongr f (fun _ => hxy)
  have hK := scalar grid.order
  have hS := scalar grid.denominator
  have power_a := congrAp2 powF hK (scalar grid.scale)
  have power_S := congrAp2 powF hK hS
  have geom := congrMul (.eqRefl (num 9)) (congrAp2 powF (scalar H) (congrSucc hS))
  exact congrMul (congrMul (congrMul (.eqRefl C) power_a) power_S) geom

private theorem budget_congr {a b e f k j : PTm n} (hab : Γ ⊢[PRAAx] a ≐ b)
    (hef : Γ ⊢[PRAAx] e ≐ f) (hkj : Γ ⊢[PRAAx] k ≐ j) : Γ ⊢[PRAAx] budget a e k ≐ budget b f j := by
  ipra_congr (budget (var 0) (var 1) (var 2) : PTm 3) with [hab,hef,hkj] using [subst_budget]

private theorem nat_scale_fact_congr (V : PTm n) {k j : PTm n} (hkj : Γ ⊢[PRAAx] k ≐ j) :
    Γ ⊢[PRAAx] natScale (fact k) V ≐ natScale (fact j) V := by
  ipra_congr (natScale (fact (var 0)) (var 1) : PTm 2) with [hkj,.eqRefl V] using [fact,subst_ap2]


private theorem exact_mesh_step (data : Data) (x Q l T : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (ha : Γ ⊢[PRAAx] le one (scalarAt data.grid.scale x))
    (hQ : Γ ⊢[PRAAx] le one Q)
    (hH : Γ ⊢[PRAAx] le (scalarAt data.horizon x) (scalarAt data.grid.denominator x*T))
    (hFine : Γ ⊢[PRAAx] le (fineFloor (scalarAt data.grid.scale x) T) Q) :
    let S := scalarAt data.grid.denominator x
    let a := scalarAt data.grid.scale x
    let A := two*pw a (num 3)
    let B := S*Q
    let h := radiusPoint one Q
    let p := meshPairAt data.grid data.horizon (sourcePos data) (sourceNeg data) x Q l
    let u := sndT p
    Γ ⊢[PRAAx] bounded u one one ⋏ lower (qsub u qone) one ((two*two)*B) ⋏
      GaussianNameReciprocal.lower h Q ⋏ distanceBounded u qone A B ⋏
      le (scalarAt data.horizon (fstT p)*A) B ⋏ bounded (quotient (qsub u qone) h) A S := by
  intro S a A B h p u
  let r := precision data.grid data.horizon (sourcePos data) (sourceNeg data) x Q
  let L := RationalHarmonicInterval.horizon (succ S) S (mesh l)
  let K := scalarAt data.grid.order x
  let v := meshRate S a Q (succ K) l L r
  let N := scalarAt data.horizon x
  have original := independent_step S a Q (succ K) l L r N T hS ha hQ (le_refl L) hH hFine
  have readU : Γ ⊢[PRAAx] v ≐ u := (snd_pair x v).eqSymm
  have readX := mesh_pair_at_input (Γ := Γ) data.grid data.horizon (sourcePos data) (sourceNeg data) x Q l
  have readN : Γ ⊢[PRAAx] scalarAt data.horizon (fstT p) ≐ N := Prf.eqCongr data.horizon (fun _ => readX)
  have gap := qsub_congr readU (.eqRefl qone)
  have step := qmul_congr gap (.eqRefl (reciprocal h))
  exact .andI (bound_congr readU (.eqRefl _) (.eqRefl _) original.andE₁)
    (.andI (lower_congr gap (.eqRefl _) (.eqRefl _) original.andE₂.andE₂.andE₁)
      (.andI original.andE₂.andE₂.andE₂.andE₂.andE₂
        (.andI (distance_congr readU (.eqRefl _) (.eqRefl _) (.eqRefl _) original.andE₂.andE₁)
          (.andI (le_congr (congrMul readN.eqSymm (.eqRefl A)) (.eqRefl _) original.andE₂.andE₂.andE₂.andE₂.andE₁)
            (bound_congr step (.eqRefl _) (.eqRefl _) original.andE₂.andE₂.andE₂.andE₁)))))

private theorem original_chart_rows (data : Data) (x Q l C T E : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (ha : Γ ⊢[PRAAx] le one (scalarAt data.grid.scale x))
    (hq : Γ ⊢[PRAAx] le one (scalarAt data.arithmetic.modulus x))
    (hK : Γ ⊢[PRAAx] le (num 3) (scalarAt data.grid.order x))
    (hQ : Γ ⊢[PRAAx] le one Q)
    (hFine : Γ ⊢[PRAAx] le (fineFloor (scalarAt data.grid.scale x) T) Q)
    (hl : Γ ⊢[PRAAx] le (harmonicClock data.grid data.horizon (sourcePos data) (sourceNeg data) x Q) l) :
    let grid := data.grid
    let H := data.horizon
    let f := sourcePos data
    let g := sourceNeg data
    let p := meshPairAt grid H f g x Q l
    let y := namedNodes grid H f g x Q
    let J := pw Q (succ (scalarAt grid.order x))
    let scale := scaledNormalizer data x
    (Γ ⊢[PRAAx] normalizedChartRows grid H f g physicalBody p y scale C Q E J) →
    (Γ ⊢[PRAAx] rowBound (scaledRows (literalRows grid H f g p) scale (nodeCount grid p))
      (samples C (nodeCount grid p) qzero (radiusPoint one Q)) (nodeCount grid p) (one+E) J) := by
  intro grid H f g p y J scale chart
  let S := scalarAt grid.denominator x
  let L := RationalHarmonicInterval.horizon (succ S) S (mesh l)
  let W := modelBuffer grid H f g physicalBody p y
  have hJ : Γ ⊢[PRAAx] le one J := pw_one_le hQ _
  have cubic := fine_floor_cubic (scalarAt grid.scale x) T Q ha hFine
  have literal : Γ ⊢[PRAAx] rowBound (literalRows grid H f g p) W (nodeCount grid p) one J :=
    row_against_physical_model grid H f g x Q l L J hS ha hQ hJ cubic (le_refl L) hl
  exact normalized_literal_rows_against_chart grid H f g physicalBody p y W scale C Q one E J
    hQ hJ (scaled_normalizer_unit_of_order data x ha hS hq hK) literal
    (model_buffer_rows (Γ := Γ) grid H f g physicalBody p y) chart

private theorem centered_moment_readback (data : Data) (x p scale C h : PTm n)
    (readX : Γ ⊢[PRAAx] fstT p ≐ x) :
    let grid := data.grid
    let H := data.horizon
    let ggrid := geometricGrid grid H
    let N' := scalarAt H (fstT p)
    let K' := scalarAt grid.order (fstT p)
    let raw := quotient (qsub (sndT p) qone) h
    Γ ⊢[PRAAx] (qmul (qmul scale (power raw K'))
        (qsub (radiusPoint (componentMoment ggrid (sourcePos data) N' (fstT p)) one)
          (radiusPoint (componentMoment ggrid (sourceNeg data) N' (fstT p)) one)) ≐
        qmul (qmul scale (power raw (scalarAt grid.order x)))
          (qsub (radiusPoint (positiveMoment data x) one) (radiusPoint (negativeMoment data x) one))) ⋏
      (natScale (fact K') (entry C zero) ≐ natScale (fact (scalarAt grid.order x)) (entry C zero)) := by
  intro grid H ggrid N' K' raw
  have readN : Γ ⊢[PRAAx] N' ≐ scalarAt H x := Prf.eqCongr H (fun _ => readX)
  have readK : Γ ⊢[PRAAx] K' ≐ scalarAt grid.order x := Prf.eqCongr grid.order (fun _ => readX)
  have moments := original_source_moments (Γ := Γ) data x
  have readP := (component_congr ggrid (sourcePos data) readN readX).eqTrans moments.andE₁
  have readM := (component_congr ggrid (sourceNeg data) readN readX).eqTrans moments.andE₂
  have rawStep := congrAp2 GaussianRationalReciprocal.powerF readK (.eqRefl raw)
  exact .andI (qmul_congr (qmul_congr (.eqRefl scale) rawStep)
    (qsub_congr (radius_congr readP (.eqRefl one)) (radius_congr readM (.eqRefl one))))
    (nat_scale_fact_congr (entry C zero) readK)

/-- Compare the original normalized centered moment to the
factorial-scaled constant coefficient of its local chart. The geometric sampling error and the
physical chart error retain independent denominators. -/
theorem original_moment_against_normalized_chart (data : Data) (x Q l C T E : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (ha : Γ ⊢[PRAAx] le one (scalarAt data.grid.scale x))
    (hq : Γ ⊢[PRAAx] le one (scalarAt data.arithmetic.modulus x))
    (hK : Γ ⊢[PRAAx] le (num 3) (scalarAt data.grid.order x))
    (hQ : Γ ⊢[PRAAx] le one Q)
    (hH : Γ ⊢[PRAAx] le (scalarAt data.horizon x) (scalarAt data.grid.denominator x*T))
    (hFine : Γ ⊢[PRAAx] le (fineFloor (scalarAt data.grid.scale x) T) Q)
    (hl : Γ ⊢[PRAAx] le (harmonicClock data.grid data.horizon (sourcePos data) (sourceNeg data) x Q) l)
    (hC : Γ ⊢[PRAAx] length C ≐ succ (scalarAt data.grid.order x)) :
    let S := scalarAt data.grid.denominator x
    let a := scalarAt data.grid.scale x
    let K := scalarAt data.grid.order x
    let N := scalarAt data.horizon x
    let J := pw Q (succ K)
    let p := meshPairAt data.grid data.horizon (sourcePos data) (sourceNeg data) x Q l
    let y := namedNodes data.grid data.horizon (sourcePos data) (sourceNeg data) x Q
    let scale := scaledNormalizer data x
    let h := radiusPoint one Q
    let A := two*pw a (num 3)
    let B := S*Q
    let P := ap2 (sumF (sourcePos data)) N x
    let M := ap2 (sumF (sourceNeg data)) N x
    let W := N*(amplitudeCap data.grid data.horizon x P*budget (N+N) (N*(N*A)) K)+
      N*(amplitudeCap data.grid data.horizon x M*budget (N+N) (N*(N*A)) K)
    let G := (scaledDenominator data x*pw S K)*B
    let geometricError := (pw a (num 3)*pw A K)*W
    let physicalError := pw Q K*(pw two K*(one+E))
    let step := power (quotient (qsub (sndT p) qone) h) K
    (Γ ⊢[PRAAx] normalizedChartRows data.grid data.horizon (sourcePos data) (sourceNeg data)
      physicalBody p y scale C Q E J) →
    (Γ ⊢[PRAAx] distanceBounded
      (qmul (qmul scale step) (qsub (radiusPoint (positiveMoment data x) one) (radiusPoint (negativeMoment data x) one)))
      (natScale (fact K) (entry C zero)) (geometricError*J+physicalError*G) (G*J)) := by
  intro S a K N J p y scale h A B P M W G geometricError physicalError step chart
  let grid := data.grid
  let H := data.horizon
  let f := sourcePos data
  let g := sourceNeg data
  let D := (two*two)*B
  let x' := fstT p
  let K' := scalarAt grid.order x'
  let N' := scalarAt H x'
  let W' := N'*(amplitudeCap grid H x' P*budget (N'+N') (N'*(N'*A)) K')+
    N'*(amplitudeCap grid H x' M*budget (N'+N') (N'*(N'*A)) K')
  have hJ : Γ ⊢[PRAAx] le one J := pw_one_le hQ (succ K)
  have hB : Γ ⊢[PRAAx] le one B := positive_product S Q hS hQ
  have h2 : Γ ⊢[PRAAx] le one (two : PTm n) := Common.one_le_succ one
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ (positive_product _ _ h2 h2) hB
  have hv := scaled_denominator_positive data x ha hS hq
  have hscale := scaled_normalizer_fractional_bound data x ha hS hq
  have readX : Γ ⊢[PRAAx] x' ≐ x := mesh_pair_at_input grid H f g x Q l
  have readN : Γ ⊢[PRAAx] N' ≐ N := Prf.eqCongr H (fun _ => readX)
  have readK : Γ ⊢[PRAAx] K' ≐ K := Prf.eqCongr grid.order (fun _ => readX)
  have sharp := exact_mesh_step data x Q l T hS ha hQ hH hFine
  have rows := original_chart_rows data x Q l C T E hS ha hq hK hQ hFine hl chart
  have caps := original_source_bounds (Γ := Γ) data x
  have hp : Γ ⊢[PRAAx] sourceBound f N' x' P := source_bound_transport f caps.andE₁ readN.eqSymm readX.eqSymm
  have hm : Γ ⊢[PRAAx] sourceBound g N' x' M := source_bound_transport g caps.andE₂ readN.eqSymm readX.eqSymm
  have lengthEq : Γ ⊢[PRAAx] length C ≐ nodeCount grid p := hC.eqTrans (congrSucc readK).eqSymm
  have compared := moment_against_normalized_chart grid H f g p scale C h Q B D S A (pw a (num 3))
    (scaledDenominator data x) P M A (one+E) J hQ hB hD hS hv hJ sharp.andE₁ sharp.andE₂.andE₁
    sharp.andE₂.andE₂.andE₁ sharp.andE₂.andE₂.andE₂.andE₁ sharp.andE₂.andE₂.andE₂.andE₂.andE₁
    sharp.andE₂.andE₂.andE₂.andE₂.andE₂ hscale hp hm lengthEq rows
  have centered := centered_moment_readback data x p scale C h readX
  have capP := amplitude_cap_congr grid H P readX
  have capM := amplitude_cap_congr grid H M readX
  have budgetRead := budget_congr (congrAdd readN readN) (congrMul readN (congrMul readN (.eqRefl A))) readK
  have readW : Γ ⊢[PRAAx] W' ≐ W := congrAdd (congrMul readN (congrMul capP budgetRead))
    (congrMul readN (congrMul capM budgetRead))
  have readG : Γ ⊢[PRAAx] (scaledDenominator data x*pw S K')*B ≐ G :=
    congrMul (congrMul (.eqRefl _) (congrAp2 powF readK (.eqRefl S))) (.eqRefl B)
  have readGeo := congrMul (congrMul (.eqRefl (pw a (num 3))) (congrAp2 powF readK (.eqRefl A))) readW
  have readPhys := congrMul (congrAp2 powF readK (.eqRefl Q))
    (congrMul (congrAp2 powF readK (.eqRefl two)) (.eqRefl (one+E)))
  exact distance_congr centered.andE₁ centered.andE₂
    (congrAdd (congrMul readGeo (.eqRefl J)) (congrMul readPhys readG)) (congrMul readG (.eqRefl J)) compared

/-- Pay the fine precision error from the actual scaled literal rows,
using the total signed amplitude and the cutoff-to-grid ratio. -/
theorem original_moment_against_literal_chart_rows (data : Data) (x Q l C T E M : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (ha : Γ ⊢[PRAAx] le one (scalarAt data.grid.scale x))
    (hq : Γ ⊢[PRAAx] le one (scalarAt data.arithmetic.modulus x))
    (hQ : Γ ⊢[PRAAx] le one Q)
    (hH : Γ ⊢[PRAAx] le (scalarAt data.horizon x) (scalarAt data.grid.denominator x*T))
    (hFine : Γ ⊢[PRAAx] le (fineFloor (scalarAt data.grid.scale x) T) Q)
    (hC : Γ ⊢[PRAAx] length C ≐ succ (scalarAt data.grid.order x)) :
    let a := scalarAt data.grid.scale x
    let K := scalarAt data.grid.order x
    let J := pw Q (succ K)
    let p := meshPairAt data.grid data.horizon (sourcePos data) (sourceNeg data) x Q l
    let scale := scaledNormalizer data x
    let U := pw a (num 3)
    let A := two*U
    let W := totalAmplitude data.grid data.horizon (sourcePos data) x+
      totalAmplitude data.grid data.horizon (sourceNeg data) x
    let step := power (quotient (qsub (sndT p) qone) (radiusPoint one Q)) K
    (Γ ⊢[PRAAx] le (U*W) (M*scaledDenominator data x)) →
    (Γ ⊢[PRAAx] rowBound
      (scaledRows (literalRows data.grid data.horizon (sourcePos data) (sourceNeg data) p) scale (nodeCount data.grid p))
      (samples C (nodeCount data.grid p) qzero (radiusPoint one Q)) (nodeCount data.grid p) E J) →
    (Γ ⊢[PRAAx] distanceBounded
      (qmul (qmul scale step) (qsub (radiusPoint (positiveMoment data x) one) (radiusPoint (negativeMoment data x) one)))
      (natScale (fact K) (entry C zero)) (M*pw A K*kernelCost T A K+pw two K*E) Q) := by
  intro a K J p scale U A W step mass rows
  let grid := data.grid
  let H := data.horizon
  let f := sourcePos data
  let g := sourceNeg data
  let S := scalarAt grid.denominator x
  let N := scalarAt H x
  let B := S*Q
  let D := (two*two)*B
  let V := scaledDenominator data x
  let h := radiusPoint one Q
  let x' := fstT p
  let K' := scalarAt grid.order x'
  let N' := scalarAt H x'
  have readX : Γ ⊢[PRAAx] x' ≐ x := mesh_pair_at_input grid H f g x Q l
  have readN : Γ ⊢[PRAAx] N' ≐ N := Prf.eqCongr H (fun _ => readX)
  have readK : Γ ⊢[PRAAx] K' ≐ K := Prf.eqCongr grid.order (fun _ => readX)
  have hB : Γ ⊢[PRAAx] le one B := positive_product S Q hS hQ
  have h2 : Γ ⊢[PRAAx] le one (two : PTm n) := Common.one_le_succ one
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ (positive_product _ _ h2 h2) hB
  have hV : Γ ⊢[PRAAx] le one V := scaled_denominator_positive data x ha hS hq
  have hJ : Γ ⊢[PRAAx] le one J := pw_one_le hQ (succ K)
  have lengthEq : Γ ⊢[PRAAx] length C ≐ nodeCount grid p := hC.eqTrans (congrSucc readK).eqSymm
  have sharp := exact_mesh_step data x Q l T hS ha hQ hH hFine
  have compared := moment_against_normalized_chart_total_weight grid H f g p scale C h Q B D S A U V A E J
    hQ hB hD hS hV hJ sharp.andE₁ sharp.andE₂.andE₁ sharp.andE₂.andE₂.andE₁ sharp.andE₂.andE₂.andE₂.andE₁
    sharp.andE₂.andE₂.andE₂.andE₂.andE₁ sharp.andE₂.andE₂.andE₂.andE₂.andE₂
    (scaled_normalizer_fractional_bound data x ha hS hq) lengthEq rows
  have centered := centered_moment_readback data x p scale C h readX
  have weightRead (e : PTm 2) : Γ ⊢[PRAAx] totalAmplitude grid H e x' ≐ totalAmplitude grid H e x :=
    congrAp2 (sumF _) readN readX
  have costRead : Γ ⊢[PRAAx] kernelCost N' A K' ≐ kernelCost N A K :=
    budget_congr (congrAdd readN readN) (congrMul readN (congrMul readN (.eqRefl A))) readK
  have Wread : Γ ⊢[PRAAx] totalAmplitude grid H f x'*kernelCost N' A K'+
      totalAmplitude grid H g x'*kernelCost N' A K' ≐ W*kernelCost N A K :=
    (congrAdd (congrMul (weightRead f) costRead) (congrMul (weightRead g) costRead)).eqTrans
      (by dsimp [W]; ipra_ring)
  have readG : Γ ⊢[PRAAx] (V*pw S K')*B ≐ (V*pw S K)*B :=
    congrMul (congrMul (.eqRefl V) (congrAp2 powF readK (.eqRefl S))) (.eqRefl B)
  have readGeo := congrMul (congrMul (.eqRefl U) (congrAp2 powF readK (.eqRefl A))) Wread
  have readPhys := congrMul (congrAp2 powF readK (.eqRefl Q))
    (congrMul (congrAp2 powF readK (.eqRefl two)) (.eqRefl E))
  have near := distance_congr centered.andE₁ centered.andE₂
    (congrAdd (congrMul readGeo (.eqRefl J)) (congrMul readPhys readG)) (congrMul readG (.eqRefl J)) compared
  exact normalized_chart_payment _ _ N S T Q U V W M A A K E hS hQ hV hH mass near

/-- Pay the original normalized comparison at the fine precision
using the total signed source amplitude and the cutoff-to-grid bound. -/
theorem original_moment_against_normalized_chart_total_weight (data : Data) (x Q l C T E M : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (ha : Γ ⊢[PRAAx] le one (scalarAt data.grid.scale x))
    (hq : Γ ⊢[PRAAx] le one (scalarAt data.arithmetic.modulus x))
    (hK : Γ ⊢[PRAAx] le (num 3) (scalarAt data.grid.order x))
    (hQ : Γ ⊢[PRAAx] le one Q)
    (hH : Γ ⊢[PRAAx] le (scalarAt data.horizon x) (scalarAt data.grid.denominator x*T))
    (hFine : Γ ⊢[PRAAx] le (fineFloor (scalarAt data.grid.scale x) T) Q)
    (hl : Γ ⊢[PRAAx] le (harmonicClock data.grid data.horizon (sourcePos data) (sourceNeg data) x Q) l)
    (hC : Γ ⊢[PRAAx] length C ≐ succ (scalarAt data.grid.order x)) :
    let a := scalarAt data.grid.scale x
    let K := scalarAt data.grid.order x
    let J := pw Q (succ K)
    let p := meshPairAt data.grid data.horizon (sourcePos data) (sourceNeg data) x Q l
    let y := namedNodes data.grid data.horizon (sourcePos data) (sourceNeg data) x Q
    let scale := scaledNormalizer data x
    let U := pw a (num 3)
    let A := two*U
    let W := totalAmplitude data.grid data.horizon (sourcePos data) x+
      totalAmplitude data.grid data.horizon (sourceNeg data) x
    let step := power (quotient (qsub (sndT p) qone) (radiusPoint one Q)) K
    (Γ ⊢[PRAAx] le (U*W) (M*scaledDenominator data x)) →
    (Γ ⊢[PRAAx] normalizedChartRows data.grid data.horizon (sourcePos data) (sourceNeg data)
      physicalBody p y scale C Q E J) →
    (Γ ⊢[PRAAx] distanceBounded
      (qmul (qmul scale step) (qsub (radiusPoint (positiveMoment data x) one) (radiusPoint (negativeMoment data x) one)))
      (natScale (fact K) (entry C zero)) (M*pw A K*kernelCost T A K+pw two K*(one+E)) Q) := by
  intro a K J p y scale U A W step mass chart
  have rows := original_chart_rows data x Q l C T E hS ha hq hK hQ hFine hl chart
  exact original_moment_against_literal_chart_rows data x Q l C T (one+E) M
    hS ha hq hQ hH hFine hC mass rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CenteredGeometricPrimeNormalizedMoment
