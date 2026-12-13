import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalScalarContext
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NearRowsMeshInterval

/-! Use the packed power estimate directly throughout the interval.
All choices which depend on a maximal context have already been eliminated. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NearRowsMeshTransfer

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit subst_unit)
open NearRowsCofinal (cutoffCoordinate)
open NearRowsFixedCenter (data subst_data)
open NearRowsMeshBudget (fixed subst_fixed)
open NearRowsNodes (cutoffRange)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderWindowIntegerSmoothing (atCutoff)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem of_near_row (g : Grid) (s : Inputs) (t J : PTm 1) (G : Fm PTm 1)
    (hd : s.twist = (atCutoff g.source).twist)
    (hq : s.leftModulus = (atCutoff g.source).modulus)
    (hJ : s.length = scalarAt J (sndT (var 0)))
    (ht : t = scalarAt (two*succ g.nearOrder) (sndT (var 0)))
    (large : [G] ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (near : [G] ⊢[PRAAx] TerminalContext.nearRow s t)
    (x u m κ j L : PTm n)
    (centres : Γ ⊢[PRAAx] data g J x u m κ L)
    (mesh : Γ ⊢[PRAAx] fixed (scalarAt g.source.mesh x) (scalarAt g.source.horizon x) L)
    (power : Γ ⊢[PRAAx] le (pw two (two*(two*succ (scalarAt g.nearOrder x)))) (unit j))
    (guards : Γ ⊢[PRAAx] interval G j L x) :
    Γ ⊢[PRAAx] cutoffRange g (unit j) (unit L) x := by
  ipra_enter [lo,hi] with [centres,mesh,power] using [subst_data,subst_fixed,subst_scalarAt,subst_unit]
  ipra_scope k sh Δ shifting [x,u,m,κ,L]
  have guard := (guards.allOpen.wk.wk.impE lo).impE hi
  have fields := NearRowsFixedCenter.at_cutoff g s t J G hd hq hJ ht large
    k x' guard u' m' κ' L' centres hi
  have bound := TerminalContext.moving_at s t G near k x' guard
  exact at_cutoff g s t G large k x' L' guard fields centres.andE₁.andE₁.andE₁
    mesh (le_trans power lo) hi bound

#print axioms of_near_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NearRowsMeshTransfer
