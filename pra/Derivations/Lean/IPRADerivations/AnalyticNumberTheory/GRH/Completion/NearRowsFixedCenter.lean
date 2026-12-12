import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NearRowsMovingCenter
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionCenterSlack

/-! Read the two arithmetic sources at one packed cutoff. The modulus,
twist and cutoff agree exactly. The exponent is doubled on the moving
side, and the fixed rounded centre has the one-sided slack we need. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open GaussianCoefficientNameBounds (unit)
open GaussianSignedObservationGrid (rounded subst_rounded)
open NearRowsCofinal (cutoffCoordinate movingSource movingNeg movingPos)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderWindowIntegerSmoothing (atCutoff at_cutoff_field at_cutoff_value)
open RHContourCenterRow (ready subst_ready)
open RHContourQuery (lift)
open RHContourTailGrid (at_base)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)

namespace NearRowsFixedCenter

variable {n : ℕ} {Γ : List (Fm PTm n)}

def fields (g : Grid) (s : Inputs) (t : PTm 1) (k x : PTm n) :=
  let a := atCutoff g.source
  let b := movingSource s t
  let y := pairT k x
  let D := fact (scalarAt a.horizon y)
  let F := fact (scalarAt b.horizon y)
  (scalarAt a.twist y ≐ scalarAt b.twist y) ⋏
    (scalarAt a.modulus y ≐ scalarAt b.modulus y) ⋏
    (scalarAt a.cutoff y ≐ k) ⋏ (scalarAt b.cutoff y ≐ k) ⋏
    (scalarAt t y ≐ two*succ (scalarAt g.nearOrder x)) ⋏
    le (num 3*k*(F*scalarAt g.centerNeg x+D*scalarAt (movingPos s t) y))
      (num 3*k*(D*scalarAt (movingNeg s t) y+F*scalarAt g.centerPos x)+F*D)

ipra_subst fields [subst_scalarAt,fact]

def data (g : Grid) (J : PTm 1) (x u m κ L : PTm n) :=
  let D := fact (scalarAt g.source.horizon x)
  ready (scalarAt g.source.modulus x) (scalarAt g.source.twist x) (scalarAt J x) u m κ L D ⋏
    (scalarAt g.centerNeg x ≐ (rounded κ D).neg) ⋏ (scalarAt g.centerPos x ≐ (rounded κ D).pos)

private theorem subst_neg {m : ℕ} (σ : Fin n → PTm m) (κ D : PTm n) :
    Syn.subst σ (rounded κ D).neg = (rounded (Syn.subst σ κ) (Syn.subst σ D)).neg :=
  congrArg ZT.neg (subst_rounded σ κ D)

private theorem subst_pos {m : ℕ} (σ : Fin n → PTm m) (κ D : PTm n) :
    Syn.subst σ (rounded κ D).pos = (rounded (Syn.subst σ κ) (Syn.subst σ D)).pos :=
  congrArg ZT.pos (subst_rounded σ κ D)

ipra_subst data [subst_scalarAt,subst_ready,subst_neg,subst_pos,fact]

theorem at_cutoff (g : Grid) (s : Inputs) (t J : PTm 1) (G : Fm PTm 1)
    (hd : s.twist = (atCutoff g.source).twist)
    (hq : s.leftModulus = (atCutoff g.source).modulus)
    (hJ : s.length = scalarAt J (sndT (var 0)))
    (ht : t = scalarAt (two*succ g.nearOrder) (sndT (var 0)))
    (large : [G] ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (k x : PTm n) (guard : Γ ⊢[PRAAx] G.subst (fun _ => pairT k x))
    (u m κ L : PTm n) (h : Γ ⊢[PRAAx] data g J x u m κ L)
    (hk : Γ ⊢[PRAAx] le k (unit L)) :
    Γ ⊢[PRAAx] fields g s t k x := by
  let y := pairT k x
  let D := fact (scalarAt g.source.horizon x)
  have key : Γ ⊢[PRAAx] ready (scalarAt s.leftModulus y) (scalarAt s.twist y)
      (scalarAt s.length y) u m κ L D := by
    rw [hq,hd,hJ]
    unfold y
    simp only [atCutoff]
    ipra_rw* [at_cutoff_field]
    exact h.andE₁
  have order : Γ ⊢[PRAAx] scalarAt t y ≐ two*succ (scalarAt g.nearOrder x) := by
    rw [ht]
    exact (at_cutoff_field _ k x).eqTrans (by
      simp only [scalarAt,two,one,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero]
      exact .eqRefl _)
  have center := NearRowsMovingCenter.at_cutoff s t G large k x guard u m κ L D key hk
  refine .andI ?_ (.andI ?_ (.andI (at_cutoff_value g.source k x)
    (.andI (at_cutoff_value g.source k x) (.andI order ?_))))
  · change Γ ⊢[PRAAx] _ ≐ scalarAt s.twist y
    rw [hd]
    exact .eqRefl _
  · change Γ ⊢[PRAAx] _ ≐ scalarAt s.leftModulus y
    rw [hq]
    exact .eqRefl _
  · have horizon : Γ ⊢[PRAAx] scalarAt (atCutoff g.source).horizon y ≐
        scalarAt g.source.horizon x := at_cutoff_field _ _ _
    ipra_rw [horizon,h.andE₂.andE₁,h.andE₂.andE₂]
    exact center

theorem of_ready {Δ : List (Fm PTm 1)} (g : Grid) (q d J u m κ T L : PTm 1)
    (hq : g.source.modulus = lift q) (hd : g.source.twist = lift d)
    (h : Δ ⊢[PRAAx] ready q d J u m κ L (fact (RHContourTailCentre.height g))) :
    Δ ⊢[PRAAx] data (RHContourTailCentre.observation g κ T L) (lift J)
      RHContourTailGrid.x u m κ L := by
  refine .andI ?_ (.andI (at_base _) (at_base _))
  change Δ ⊢[PRAAx] ready (scalarAt g.source.modulus RHContourTailGrid.x)
    (scalarAt g.source.twist RHContourTailGrid.x) (scalarAt (lift J) RHContourTailGrid.x)
    u m κ L (fact (RHContourTailCentre.height g))
  rw [hq,hd]
  ipra_rw* [at_base]
  exact h

#print axioms at_cutoff

end NearRowsFixedCenter

namespace OrdinaryInvolutionBounded.Parameters

theorem center_data {Γ : List (Fm PTm 1)} (s : Parameters) (N y : PTm 1)
    (hN : Γ ⊢[PRAAx] le (num 100) N) :
    let r := s.actual N y
    let L := r.initialLength s.W s.D s.c (s.level N y)
    Γ ⊢[PRAAx] NearRowsFixedCenter.data (r.observation L) (lift r.w.J) RHContourTailGrid.x
      (s.stage N y) (s.precision N y) r.κ L := by
  intro r L
  exact NearRowsFixedCenter.of_ready (r.longGrid L) OrdinaryInvolutionLogEulerRows.modulus
    r.d r.w.J (s.stage N y) (s.precision N y) r.κ r.plan.chart.T L rfl rfl (s.center_slack N y hN)

#print axioms center_data

end OrdinaryInvolutionBounded.Parameters

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
