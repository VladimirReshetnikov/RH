import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NearRowsMeshChange
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NearRowsMovingMesh
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NearRowsFixedCenter
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Order

/-! Across different scale blocks the two sources need not agree on
the harmonic mesh or on the centre. The extra exponent in the moving
estimate pays the resulting error at every sufficiently large cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NearRowsMeshTransfer

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open GaussianCoefficientNameBounds (unit)
open GaussianRootSchedule (binaryLength binary_length_correct)
open NearRowsCofinal (cutoffCoordinate movingSource movingNeg movingPos movingPower)
open NearRowsMeshBudget (fixed)
open NearRowsNodes (cutoffPower nearPower)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderHarmonicBound (remainderDen)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderWindowIntegerSmoothing (atCutoff at_cutoff_field)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem at_cutoff (g : Grid) (s : Inputs) (t : PTm 1) (G : Fm PTm 1)
    (large : [G] ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (k x L : PTm n) (guard : Γ ⊢[PRAAx] G.subst (fun _ => pairT k x))
    (fields : Γ ⊢[PRAAx] NearRowsFixedCenter.fields g s t k x)
    (hq : Γ ⊢[PRAAx] le one (scalarAt g.source.modulus x))
    (mesh : Γ ⊢[PRAAx] fixed (scalarAt g.source.mesh x) (scalarAt g.source.horizon x) L)
    (lo : Γ ⊢[PRAAx] le (pw two (two*(two*succ (scalarAt g.nearOrder x)))) k)
    (hi : Γ ⊢[PRAAx] le k (unit L))
    (bound : Γ ⊢[PRAAx] movingPower s t k x) :
    Γ ⊢[PRAAx] cutoffPower g k x := by
  let a := atCutoff g.source
  let b := movingSource s t
  let y := pairT k x
  let u := scalarAt (movingNeg s t) y
  let v := scalarAt (movingPos s t) y
  let e := succ (scalarAt g.nearOrder x)
  unfold NearRowsFixedCenter.fields at fields
  ipra_rcases fields as ⟨hd,hmod,hg,hs,order,centre⟩
  have q : Γ ⊢[PRAAx] le one (scalarAt b.modulus y) :=
    le_congr (.eqRefl _) ((at_cutoff_field g.source.modulus k x).eqSymm.eqTrans hmod) hq
  have hφ := Common.one_le_of_pos
    (LeanProofs.IPRA.AnalyticNumberTheory.Order.phi_pos (Common.pos_of_one_le q))
  have grid : Γ ⊢[PRAAx] fixed (scalarAt a.mesh y) (scalarAt a.horizon y) L := by
    simp only [a,y,atCutoff,fixed]
    ipra_rw* [at_cutoff_field]
    exact mesh
  have paid := NearRowsMovingMesh.at_cutoff s t G large k x guard
  have close := NearRowsMeshChange.compare b a k y (binaryLength k) L u v
    (scalarAt g.centerNeg x) (scalarAt g.centerPos x) hs hg hd hmod hφ paid grid
    (binary_length_correct k).andE₁ hi centre
  refine NearRowsSlack.near b a k e y u v (scalarAt g.centerNeg x) (scalarAt g.centerPos x)
    lo ?_ close ?_
  · have hk := le_trans (pw_one_le Common.one_le_two _) lo
    have pos := le_congr (.eqRefl _) hs.eqSymm hk
    have f := GammaEulerMesh.factorial_positive (Γ := Γ) (scalarAt b.cutoff y)
    have r := GammaEulerMesh.factorial_positive (Γ := Γ) (scalarAt b.horizon y)
    ipra_pos with [hφ,pos,f,r] using [remainderDen]
  · unfold nearPower
    ipra_rw [← order]
    exact bound

#print axioms at_cutoff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NearRowsMeshTransfer
