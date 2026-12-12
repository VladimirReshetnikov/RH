import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinBarrierFold
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinExplicitCompare
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinLogComparison

/-! All three analytic explicit summands on the actual shifted
right-hand Mellin grid, evaluated at one encoded vertex. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinExplicitVertex

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (bounded_add bounded_mono)
open FarRightValue (explicitPart)
open GaussianCoefficientNameBounds (unit)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianEulerExponentCompactBounds (source)
open GaussianEulerIntegrandName (coefficient)
open GaussianGammaEulerHeadShift (shifted)
open GaussianNamedDifferenceQuotient (inverse separated)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded qnegative qsub)
open GaussianRationalReciprocal (qone reciprocal)
open GaussianRationalSyntheticBounds (natCode)
open GaussianRationalSyntheticDivision (qmul_congr)
open MellinBridgePower (mellinPoint)
open PrimeRemainderDyadicLaplaceQuadrature (Grid meshScale nodeDen nodeNum)
open PrimeRemainderMellinDirichletPrefix (panels)
open PrimeRemainderMellinStrictRight (gap)
open RationalArgmin (rationalLE)
open RetainedHorizontalContourGeometry (point)
open RHContourMellinBarrierChart (numerator nonpositive_exponent)
open RHContourMellinExplicit (explicit)
open RHContourMellinExplicitCompare (explicit_against_value cost)
open RHContourMellinLogCell (cellCost)
open RHContourMellinPrimitiveUnit (meshCost)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem first_source (a b j : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (right : Γ ⊢[PRAAx] le a (num 3*b)) (vert : Γ ⊢[PRAAx] le j (two*b)) :
    Γ ⊢[PRAAx] source (shifted (mellinPoint a b j (b*one) b) (b*b)) (num 8) (b*b) one := by
  let B := b*b
  have hB := Common.one_le_mul b b hb hb
  have raw := bounded_add (DecayGridPoint.point_bounded (Γ := Γ) a b j one) (DecayGridPoint.translation_bounded B)
  refine .andI hB (.andI (le_refl _) (bounded_mono raw ?_))
  dsimp only [B]
  ipra_le 𝔞 b*𝔞 b+(𝔞 b)*sl right+(𝔞 b)*sl vert

theorem at_vertex (g : Grid) (z B : PTm 1) (T L x m l pBar a b j C E K κ f A H : PTm n)
    (off : Γ ⊢[PRAAx] scalarAt g.offset x ≐ zero)
    (hT : Γ ⊢[PRAAx] le one T) (hb : Γ ⊢[PRAAx] le one b)
    (left : Γ ⊢[PRAAx] le (two*b) a) (right : Γ ⊢[PRAAx] le a (num 3*b))
    (vert : Γ ⊢[PRAAx] le j (two*b))
    (readZ : Γ ⊢[PRAAx] scalarAt z x ≐ mellinPoint a b j (b*one) b)
    (readB : Γ ⊢[PRAAx] scalarAt B x ≐ b*b)
    (hE : Γ ⊢[PRAAx] le one E) (hC : Γ ⊢[PRAAx] le C E)
    (hK : Γ ⊢[PRAAx] bounded K A one) (hκ : Γ ⊢[PRAAx] bounded κ H one)
    (hf : Γ ⊢[PRAAx] bounded (reciprocal f) one one) :
    let N := panels g T x
    let D := nodeDen g x
    let v := scalarAt g.gridClock x
    let P := scalarAt g.logClock x
    let t := monus P v
    (Γ ⊢[PRAAx] le (num 10) D) → (Γ ⊢[PRAAx] le (v+v) P) →
    (Γ ⊢[PRAAx] le (v+v) t) → (Γ ⊢[PRAAx] le m t) →
    (Γ ⊢[PRAAx] le T (unit P)) → (Γ ⊢[PRAAx] le m P) →
    (Γ ⊢[PRAAx] le (unit m) T) → (Γ ⊢[PRAAx] le (L*unit m) T) → (Γ ⊢[PRAAx] le T (unit L)) →
    (Γ ⊢[PRAAx] le (meshCost (num 8) T*unit m) D) →
    (Γ ⊢[PRAAx] le (meshCost (num 9) T*unit m) D) →
    (Γ ⊢[PRAAx] le ((T*cellCost (num 8) T L)*unit m) D) →
    (Γ ⊢[PRAAx] le (T*num 14*unit m) (unit l)) → (Γ ⊢[PRAAx] le l P) → (Γ ⊢[PRAAx] le l pBar) →
    (Γ ⊢[PRAAx] le (meshScale g x*(nodeNum g N x+D)) (scalarAt g.source.horizon x)) →
    (Γ ⊢[PRAAx] distanceBounded (explicit g g.logClock z B N x pBar C E K κ f)
      (explicitPart K (radiusPoint C E) κ f (point a b j (b*one))) (cost A H) (unit m)) := by
  intro N D v P t room clock tClock logLate late low fine tail cap mesh₀ mesh₁ meshLog paid lP lBar horizon
  let B' := scalarAt B x
  let Z₀ := scalarAt z x
  let Z := shifted Z₀ B'
  let I := inverse Z B'
  let S := B'*E
  let W₀ := numerator Z₀ B' C E
  let W := shifted W₀ S
  let β := radiusPoint C E
  let s := point a b j (b*one)
  let Q := reciprocal (qsub s qone)
  have hb' := le_congr (.eqRefl _) readB.eqSymm (Common.one_le_mul b b hb hb)
  have ha : Γ ⊢[PRAAx] lt b a := by ipra_le sl left+sl hb
  have sep : Γ ⊢[PRAAx] separated Z B' := by
    unfold Z Z₀ B'
    ipra_rw [readZ,readB]
    exact DecayGridPoint.shifted_separated a b j one hb ha
  have inv : Γ ⊢[PRAAx] bounded I one one ⋏ qnegative I ≐ Q := by
    unfold I Z Z₀ B'
    ipra_rw [readZ,readB]
    exact RHContourMellinPlainChart.inverse_at_vertex a b j hb left
  have src : Γ ⊢[PRAAx] source (shifted Z B') (num 8) B' one := by
    unfold Z Z₀ B'
    ipra_rw [readZ,readB]
    exact RHContourMellinPlainChart.shifted_source a b j hb right vert
  have lower : Γ ⊢[PRAAx] source Z (num 8) B' one := by
    unfold Z Z₀ B'
    ipra_rw [readZ,readB]
    exact first_source a b j hb right vert
  have margin : Γ ⊢[PRAAx] gap Z₀ B' one := by
    unfold Z₀ B'
    ipra_rw [readZ,readB]
    exact RHContourMellinPlainChart.fixed_gap a b j left
  have r8 : Γ ⊢[PRAAx] le (num 8+one) D := le_trans (by ipra_le!) room
  have r9 : Γ ⊢[PRAAx] le (num 9+one) D := le_trans (by ipra_le!) room
  have pl := RHContourMellinPlainComparison.against_inverse g g.logClock z B T (num 8) x m off hT
    (by ipra_le!) sep inv.andE₁ src margin r8 clock mesh₀ fine late low
  have lg := RHContourMellinLogComparison.against_inverse_square g g.logClock z B T (num 8) L x m off hT
    (by ipra_le!) sep inv.andE₁ src lower margin r8 clock tClock cap tail horizon meshLog late low logLate pl
  have readLog := (FarRightPrincipalChart.negative_times_negative (Γ := Γ) I I).eqSymm.eqTrans
    (qmul_congr inv.andE₂ inv.andE₂)
  have neg : Γ ⊢[PRAAx] rationalLE (fstT (coefficient Z B')) (natCode zero) := by
    unfold Z Z₀ B'
    ipra_rw [readZ,readB]
    exact nonpositive_exponent a b j hb
  have barInv : Γ ⊢[PRAAx] separated W S ⋏ bounded (inverse W S) one one ⋏
      qnegative (inverse W S) ≐ reciprocal (qsub s β) := by
    unfold W W₀ S Z₀ B'
    ipra_rw [readZ,readB]
    exact RHContourMellinBarrierChart.inverse_at_vertex a b j C E hb hE hC left
  have barSrc : Γ ⊢[PRAAx] source (shifted W S) (num 9) S one := by
    unfold W W₀ S Z₀ B'
    ipra_rw [readZ,readB]
    exact RHContourMellinBarrierChart.shifted_source a b j C E hb hE right vert
  have barMargin : Γ ⊢[PRAAx] gap W₀ S one := by
    unfold W₀ S Z₀ B'
    ipra_rw [readZ,readB]
    exact RHContourMellinBarrierChart.fixed_gap a b j C E left
  have br := RHContourMellinBarrierFold.against_inverse g g.logClock z B T (num 9) x pBar P C E m l
    off hT (by ipra_le!) hE hb' lP lBar lP neg paid barInv.andE₁ barInv.andE₂.andE₁ barSrc barMargin r9 clock
    mesh₁ fine late low
  exact explicit_against_value g g.logClock z B N x pBar C E K κ f s β A H m hK hκ hf
    (distance_congr (.eqRefl _) barInv.andE₂.andE₂ (.eqRefl _) (.eqRefl _) br)
    (distance_congr (.eqRefl _) readLog (.eqRefl _) (.eqRefl _) lg)
    (distance_congr (.eqRefl _) inv.andE₂ (.eqRefl _) (.eqRefl _) pl)

#print axioms at_vertex

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinExplicitVertex
