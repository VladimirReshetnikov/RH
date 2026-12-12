import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NearRowsMeshTransfer
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NearRowsMovingScalar

/-! Transfer the eleven-unit scalar inequality to every integer
cutoff in a fixed dyadic interval. Only the guard and the scalar
row are read at the packed input. All mesh and centre budgets on
the fixed side are shared by the interval. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NearRowsMeshTransfer

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit subst_unit)
open NearRowsCofinal (cutoffCoordinate)
open NearRowsFixedCenter (data subst_data)
open NearRowsMeshBudget (fixed subst_fixed)
open NearRowsNodes (cutoffRange)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderWindowIntegerSmoothing (atCutoff)
open ScalarElevenCofinal (scalarAtCutoff11)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def interval (P : Fm PTm 1) (j L x : PTm n) : Fm PTm n := .all
  (le (unit (Syn.shift j)) (var 0) ⟶ le (var 0) (unit (Syn.shift L)) ⟶
    P.subst (fun _ => pairT (var 0) (Syn.shift x)))

theorem of_scalar (g : Grid) (s : Inputs) (t J M : PTm 1) (G : Fm PTm 1)
    (hd : s.twist = (atCutoff g.source).twist)
    (hq : s.leftModulus = (atCutoff g.source).modulus)
    (hJ : s.length = scalarAt J (sndT (var 0)))
    (ht : t = scalarAt (two*succ g.nearOrder) (sndT (var 0)))
    (src : [G] ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : [G] ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hM : [G] ⊢[PRAAx] le one M)
    (x u m κ j L : PTm n)
    (centres : Γ ⊢[PRAAx] data g J x u m κ L)
    (mesh : Γ ⊢[PRAAx] fixed (scalarAt g.source.mesh x) (scalarAt g.source.horizon x) L)
    (power : Γ ⊢[PRAAx] le (pw two (two*(two*succ (scalarAt g.nearOrder x)))) (unit j))
    (guards : Γ ⊢[PRAAx] interval G j L x)
    (scalar : Γ ⊢[PRAAx] interval (scalarAtCutoff11 s t M) j L x) :
    Γ ⊢[PRAAx] cutoffRange g (unit j) (unit L) x := by
  ipra_enter [lo,hi] with [centres,mesh,power] using [subst_data,subst_fixed,subst_scalarAt,subst_unit]
  ipra_scope k sh Δ shifting [x,u,m,κ,L]
  have guard := (guards.allOpen.wk.wk.impE lo).impE hi
  have row := (scalar.allOpen.wk.wk.impE lo).impE hi
  have fields := NearRowsFixedCenter.at_cutoff g s t J G hd hq hJ ht large
    k x' guard u' m' κ' L' centres hi
  have bound := NearRowsMovingScalar.moving s t M G src.andE₁ src.andE₂ large hM k x' guard row
  exact at_cutoff g s t G large k x' L' guard fields centres.andE₁.andE₁.andE₁
    mesh (le_trans power lo) hi bound

#print axioms of_scalar

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NearRowsMeshTransfer
