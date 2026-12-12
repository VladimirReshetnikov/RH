import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInitialReport
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourCorrectionProgram
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRowBound

/-! A fixed physical prefix has a bound independent of mesh refinement
and of the degree of the initial polynomial. Translation along the
entire continuation path uses at most seven times the physical log. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourCorrectionMass

open_ipra
open LeanProofs.IPRA.Analysis
open FinitePolePilotChain (diskCap)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianPositiveExponentialMajorant (disk_bound)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one_right)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen)
open PrimeRemainderMellinDirichletPrefix (panels)
open RHContourBarrierRebase (barrier_bound)
open RHContourInitialNodes (evaluation row_at perturbation atNode)
open RHContourInitialSplit (table)
open RHContourMellinGrid (log_bound)
open RHContourMellinWindow (logNode subst_nodeDen)
open RHContourRealBound (path)
open RHContourRealPath (start scale steps scale_positive)
open RHContourRowBound (before)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def factor (j : PTm n) := num 4*pw (num 3) (num 7*j)
def amount (j R : PTm n) := unit j*(R*factor j)

def weights (g : Grid) (μ : PTm 2) (N x R : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    bounded (inst2 μ (var 0) (Syn.shift x)) (Syn.shift R) (nodeDen g (Syn.shift x)))

ipra_subst factor
ipra_subst amount
ipra_subst weights [Syn.shift_subst,Syn.subst_shift,subst_nodeDen]

private theorem reach (W C E D v : PTm n)
    (hW : Γ ⊢[PRAAx] le one W) (hE : Γ ⊢[PRAAx] le one E) (hD : Γ ⊢[PRAAx] le one D)
    (room : Γ ⊢[PRAAx] le (num 128) (E*D))
    (hv : Γ ⊢[PRAAx] bounded v (steps W C E D+num 128) one) :
    Γ ⊢[PRAAx] bounded (perturbation W E D v) (num 7) one := by
  have hS := scale_positive W E D hW hE hD
  have step : Γ ⊢[PRAAx] le (steps W C E D) (num 6*scale W E D) := by
    refine le_trans (mul_le_mul_right D (Common.monus_le_self _ _)) ?_
    ipra_le! with [mul_le_mul_right (E*D) hW] using [scale,start]
  have fit : Γ ⊢[PRAAx] le (steps W C E D+num 128) (num 7*scale W E D) := by
    ipra_le! with [step,room,mul_le_mul_right (E*D) hW] using [scale]
  unfold perturbation
  ipra_bound_arith with [radius_bounded one _ hS,fit]

variable (g : Grid) (μ : PTm 2)

theorem sum (N x d j W C E D R v : PTm n)
    (route : Γ ⊢[PRAAx] path g x W C E D)
    (off : Γ ⊢[PRAAx] scalarAt g.offset x ≐ zero)
    (hN : Γ ⊢[PRAAx] le N (panels g (unit j) x))
    (rows : Γ ⊢[PRAAx] weights g μ N x R)
    (hv : Γ ⊢[PRAAx] bounded (perturbation W E D v) (num 7) one) :
    Γ ⊢[PRAAx] bounded (evaluate (table g μ d N x) v) (N*(R*factor j)) (nodeDen g x) := by
  have hb : Γ ⊢[PRAAx] le one (nodeDen g x) := unit_positive _
  ipra_rw [evaluation g μ d N x v]
  ipra_qsum_bound [hi] with [route,off,hN,hv,hb] using [subst_scalarAt,subst_nodeDen,panels]
  ipra_scope i sh Δ shifting [d,x,j,W,C,E,D,v]
  have w := rows.allOpen.wk.impE hi
  have small := before g i (unit j') x' (unit_positive _) off (lt_of_lt_of_le hi hN)
  have log := log_bound g i x' j' (le_of_lt small)
  have kernel := barrier_bound (scalarAt g.kernelClock x') (nodeNum g i x') (nodeDen g x')
    (start W') W' hb (le_add_right _ _) route.andE₁
  have exp := disk_bound (Γ := Δ) (qmul (perturbation W' E' D' v') (logNode g i x'))
    (num 7*j') d' (bounded_product_one_right (le_refl _) hv log)
  exact bound_congr (row_at g μ i d' x' v' W' C' E' D' route).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_product_one_right hb w (bounded_product_one_right (le_refl _) kernel exp))

theorem disk (N x d j W C E D R : PTm n)
    (route : Γ ⊢[PRAAx] path g x W C E D)
    (room : Γ ⊢[PRAAx] le (num 128) (E*D))
    (off : Γ ⊢[PRAAx] scalarAt g.offset x ≐ zero)
    (hN : Γ ⊢[PRAAx] le N (panels g (unit j) x))
    (rows : Γ ⊢[PRAAx] weights g μ N x R) :
    Γ ⊢[PRAAx] diskCap (table g μ d N x) (steps W C E D+num 128) one (amount j R) one := by
  have hb : Γ ⊢[PRAAx] le one (nodeDen g x) := unit_positive _
  have cost : Γ ⊢[PRAAx] le (N*(R*factor j)*one) (amount j R*nodeDen g x) := by
    have cut : Γ ⊢[PRAAx] le (pred (unit j)) (unit j) :=
      le_congr (.eqRefl _) (Common.pos_of_one_le (unit_positive _)).eqSymm (le_succ_self _)
    have h := le_trans hN (mul_le_mul_right _ cut)
    exact le_congr (Common.mul_one_right _).eqSymm (by unfold amount; ipra_ring)
      (mul_le_mul_right _ h)
  unfold diskCap
  ipra_enter [hv] with [route,room,off,hN,rows,hb,cost] using [subst_scalarAt,subst_nodeDen,panels]
  have guard := reach _ _ _ _ _ route.andE₁ route.andE₂.andE₁ route.andE₂.andE₂.andE₁ room hv
  exact bounded_radius_mono _ _ _ _ _ hb (le_refl _) cost
    (sum g μ _ _ _ _ _ _ _ _ _ _ route off hN rows guard)

#print axioms sum
#print axioms disk

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourCorrectionMass
