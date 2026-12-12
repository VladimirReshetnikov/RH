import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinPlainChart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinPlainEndpoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinPrimitiveUnit

/-! The literal pure power fold on the Mellin grid provides the
reciprocal factor of the explicit terms. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinPlainComparison

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerExponentCompactBounds (source)
open GaussianEulerIntegrandName (coefficient_bound)
open GaussianGammaEulerHeadShift (shifted)
open GaussianNamedDifferenceQuotient (inverse separated)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalFiniteSum (sum)
open GaussianRationalMetric (bounded distanceBounded qnegative qsub)
open GaussianRationalReciprocal (qone reciprocal)
open MellinBridgePower (mellinPoint)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeDen)
open PrimeRemainderMellinDirichletPrefix (mesh_ends_at_cutoff panels)
open PrimeRemainderMellinPowerSum (quadrature)
open PrimeRemainderMellinStrictRight (gap shifted_orders)
open RetainedHorizontalContourGeometry (point)
open RHContourMellinExplicit (plain)
open RHContourMellinPlainChart (inverse_at_vertex shifted_source fixed_gap)
open RHContourMellinPlainEndpoint (primitive_at_cutoff)
open RHContourMellinPlainPrimitive (quadrature_readback)
open RHContourMellinPrimitiveUnit (meshCost dyadic_power)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem quadrature_against_inverse (P Z₀ E T R N v m : PTm n)
    (hT : Γ ⊢[PRAAx] le one T) (hR : Γ ⊢[PRAAx] le one R) :
    let D := unit v
    let Z := shifted Z₀ E
    (Γ ⊢[PRAAx] D+N ≐ T*D) →
    (Γ ⊢[PRAAx] separated Z E) → (Γ ⊢[PRAAx] bounded (inverse Z E) one one) →
    (Γ ⊢[PRAAx] source (shifted Z E) R E one) → (Γ ⊢[PRAAx] gap Z₀ E one) →
    (Γ ⊢[PRAAx] le (R+one) D) → (Γ ⊢[PRAAx] le (v+v) P) →
    (Γ ⊢[PRAAx] le (meshCost R T*unit m) D) → (Γ ⊢[PRAAx] le (unit m) T) →
    (Γ ⊢[PRAAx] le T (unit P)) → (Γ ⊢[PRAAx] le m P) →
    (Γ ⊢[PRAAx] distanceBounded (quadrature P Z E D D N) (qnegative (inverse Z E)) (num 10) (unit m)) := by
  intro D Z geom sep inv src right room clock mesh fine late low
  have hD := unit_positive (Γ := Γ) v
  have hU := unit_positive (Γ := Γ) m
  have tab := dyadic_power P Z R E T D v N sep inv src (le_refl _)
    (le_congr geom.eqSymm (.eqRefl _) (le_refl _)) room clock
  have first := distance_radius_mono _ _ _ _ one (unit m) hD hU
    (le_congr (.eqRefl _) (one_mul _).eqSymm mesh) (distance_symmetric _ _ _ _ hD tab)
  have cap := coefficient_bound (shifted Z E) R E src.andE₁ src.andE₂.andE₂
  have upper := (shifted_orders Z₀ E one sep.andE₁ (le_refl _) right).andE₁
  have sourceEnd : Γ ⊢[PRAAx] GaussianEulerVerticalExponentReference.source (shifted Z E) R E (D*T) D :=
    .andI (.andI src.andE₁ src.andE₂.andE₂) (.andI (Common.one_le_mul D T hD hT) hD)
  have last := primitive_at_cutoff P Z R E T D N (R+one) m hT hR
    (geom.eqTrans (mul_comm T D)) sourceEnd upper cap inv fine late low
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hU first last)

theorem against_inverse (g : Grid) (p z B : PTm 1) (T R x m : PTm n)
    (off : Γ ⊢[PRAAx] scalarAt g.offset x ≐ zero)
    (hT : Γ ⊢[PRAAx] le one T) (hR : Γ ⊢[PRAAx] le one R) :
    let D := nodeDen g x
    let N := panels g T x
    let v := scalarAt g.gridClock x
    let P := scalarAt p x
    let Z₀ := scalarAt z x
    let E := scalarAt B x
    let Z := shifted Z₀ E
    (Γ ⊢[PRAAx] separated Z E) → (Γ ⊢[PRAAx] bounded (inverse Z E) one one) →
    (Γ ⊢[PRAAx] source (shifted Z E) R E one) → (Γ ⊢[PRAAx] gap Z₀ E one) →
    (Γ ⊢[PRAAx] le (R+one) D) → (Γ ⊢[PRAAx] le (v+v) P) →
    (Γ ⊢[PRAAx] le (meshCost R T*unit m) D) → (Γ ⊢[PRAAx] le (unit m) T) →
    (Γ ⊢[PRAAx] le T (unit P)) → (Γ ⊢[PRAAx] le m P) →
    (Γ ⊢[PRAAx] distanceBounded (sum (plain g p z B) N x) (qnegative (inverse Z E)) (num 10) (unit m)) := by
  intro D N v P Z₀ E Z sep inv src right room clock mesh fine late low
  exact distance_congr (quadrature_readback g p z B N x off).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (quadrature_against_inverse P Z₀ E T R N v m hT hR (mesh_ends_at_cutoff g T x hT)
      sep inv src right room clock mesh fine late low)

theorem at_vertex (g : Grid) (p z B : PTm 1) (T x m a b j : PTm n)
    (off : Γ ⊢[PRAAx] scalarAt g.offset x ≐ zero)
    (hT : Γ ⊢[PRAAx] le one T) (hb : Γ ⊢[PRAAx] le one b)
    (left : Γ ⊢[PRAAx] le (two*b) a) (right : Γ ⊢[PRAAx] le a (num 3*b))
    (vert : Γ ⊢[PRAAx] le j (two*b))
    (readZ : Γ ⊢[PRAAx] scalarAt z x ≐ mellinPoint a b j (b*one) b)
    (readB : Γ ⊢[PRAAx] scalarAt B x ≐ b*b)
    (room : Γ ⊢[PRAAx] le (num 8+one) (nodeDen g x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x+scalarAt g.gridClock x) (scalarAt p x))
    (mesh : Γ ⊢[PRAAx] le (meshCost (num 8) T*unit m) (nodeDen g x))
    (fine : Γ ⊢[PRAAx] le (unit m) T) (late : Γ ⊢[PRAAx] le T (unit (scalarAt p x)))
    (low : Γ ⊢[PRAAx] le m (scalarAt p x)) :
    Γ ⊢[PRAAx] distanceBounded (sum (plain g p z B) (panels g T x) x)
      (reciprocal (qsub (point a b j (b*one)) qone)) (num 10) (unit m) := by
  let Z := shifted (scalarAt z x) (scalarAt B x)
  let E := scalarAt B x
  have ha : Γ ⊢[PRAAx] lt b a := by ipra_le sl left + sl hb
  have sep : Γ ⊢[PRAAx] separated Z E := by
    unfold Z E
    ipra_rw [readZ,readB]
    exact DecayGridPoint.shifted_separated a b j one hb ha
  have inv := inverse_at_vertex a b j hb left
  have invBound : Γ ⊢[PRAAx] bounded (inverse Z E) one one := by
    unfold Z E
    ipra_rw [readZ,readB]
    exact inv.andE₁
  have readInv : Γ ⊢[PRAAx] qnegative (inverse Z E) ≐ reciprocal (qsub (point a b j (b*one)) qone) := by
    unfold Z E
    ipra_rw [readZ,readB]
    exact inv.andE₂
  have src : Γ ⊢[PRAAx] source (shifted Z E) (num 8) E one := by
    unfold Z E
    ipra_rw [readZ,readB]
    exact shifted_source a b j hb right vert
  have margin : Γ ⊢[PRAAx] gap (scalarAt z x) E one := by
    unfold E
    ipra_rw [readZ,readB]
    exact fixed_gap a b j left
  exact distance_congr (.eqRefl _) readInv (.eqRefl _) (.eqRefl _)
    (against_inverse g p z B T (num 8) x m off hT (by ipra_le!)
      sep invBound src margin room clock mesh fine late low)

#print axioms against_inverse
#print axioms at_vertex

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinPlainComparison
