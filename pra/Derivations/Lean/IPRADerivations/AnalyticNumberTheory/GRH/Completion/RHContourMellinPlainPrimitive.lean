import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinExplicit
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderMellinDirichletPrefix

/-! The unweighted explicit Mellin part is a power primitive on the
same finite dyadic grid as the prime term. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinPlainPrimitive

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerExponentCompactBounds (source)
open GaussianGammaEulerHeadShift (shifted)
open GaussianNamedDifferenceQuotient (separated)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalFiniteSum (sum termsEqual)
open GaussianRationalMetric (distanceBounded)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen)
open PrimeRemainderMellinDirichletPrefix (mesh_ends_at_cutoff panels)
open PrimeRemainderMellinPowerCell (panel)
open PrimeRemainderMellinPowerSum (cost data dyadic_mellin_power panel_body_at panelBody primitiveDiff quadrature)
open RHContourMellinExplicit (plain plain_at)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem plain_row (g : Grid) (p z B : PTm 1) (i x : PTm n)
    (offset : Γ ⊢[PRAAx] scalarAt g.offset x ≐ zero) :
    let D := nodeDen g x
    Γ ⊢[PRAAx] inst2 (plain g p z B) i x ≐
      inst2 panelBody i (data (scalarAt p x) (shifted (scalarAt z x) (scalarAt B x)) (scalarAt B x) D D) := by
  intro D
  let P := scalarAt p x
  let E := scalarAt B x
  let Z := shifted (scalarAt z x) E
  have here : Γ ⊢[PRAAx] nodeNum g i x ≐ D+i :=
    congrAdd (.eqRefl _) ((congrAdd offset (.eqRefl _)).eqTrans (zero_add _))
  rw [plain_at]
  change Γ ⊢[PRAAx] panel P Z E (nodeNum g i x) D ≐ inst2 panelBody i (data P Z E D D)
  have read : Γ ⊢[PRAAx] panel P Z E (nodeNum g i x) D ≐ panel P Z E (D+i) D := by
    ipra_congr (panel (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5) with
      [.eqRefl P,.eqRefl Z,.eqRefl E,here,.eqRefl D] using [panel,GaussianEulerPowerIncrement.point]
  exact read.eqTrans (panel_body_at P Z E D D i).eqSymm

theorem quadrature_readback (g : Grid) (p z B : PTm 1) (N x : PTm n)
    (offset : Γ ⊢[PRAAx] scalarAt g.offset x ≐ zero) :
    let D := nodeDen g x
    Γ ⊢[PRAAx] sum (plain g p z B) N x ≐
      quadrature (scalarAt p x) (shifted (scalarAt z x) (scalarAt B x)) (scalarAt B x) D D N := by
  intro D
  apply GaussianRationalFiniteSum.sum_congr_bounded
  unfold termsEqual
  ipra_enter [_live] with [offset] using [SignedGammaWindowSelection.Grid.subst_scalarAt]
  simpa only [D,Syn.shift,PrimeRemainderMellinPowerSum.subst_data,GaussianGammaEulerHeadShift.subst_shifted,
    SignedGammaWindowSelection.Grid.subst_scalarAt,RHContourMellinWindow.subst_nodeDen] using
    plain_row g p z B (var 0) (Syn.shift x) offset

theorem at_cutoff (g : Grid) (p z B : PTm 1) (T R x : PTm n)
    (off : Γ ⊢[PRAAx] scalarAt g.offset x ≐ zero) (hT : Γ ⊢[PRAAx] le one T) :
    let D := nodeDen g x
    let N := panels g T x
    let P := scalarAt p x
    let Z := shifted (scalarAt z x) (scalarAt B x)
    let E := scalarAt B x
    let v := scalarAt g.gridClock x
    (Γ ⊢[PRAAx] separated Z E) → (Γ ⊢[PRAAx] source (shifted Z E) R E one) →
    (Γ ⊢[PRAAx] le (R+one) D) → (Γ ⊢[PRAAx] le (v+v) P) →
    (Γ ⊢[PRAAx] distanceBounded (sum (plain g p z B) N x)
      (primitiveDiff P Z E D D N) (cost R E T) D) := by
  intro D N P Z E v sep src small clock
  have geom := mesh_ends_at_cutoff g T x hT
  exact distance_symmetric _ _ _ _ (unit_positive v)
    (distance_congr (.eqRefl _) (quadrature_readback g p z B N x off).eqSymm (.eqRefl _) (.eqRefl _)
      (dyadic_mellin_power P Z R E T D v N sep src (le_refl _) (le_congr geom.eqSymm (.eqRefl _) (le_refl _))
        small clock))

#print axioms quadrature_readback
#print axioms at_cutoff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinPlainPrimitive
