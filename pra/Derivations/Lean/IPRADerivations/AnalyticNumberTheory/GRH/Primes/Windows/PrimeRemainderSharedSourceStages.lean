import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderSharedEulerClocks

/-! Configure the literal source using the shared scan, the selected
Euler observation, and the later common factorial horizon. -/

set_option autoImplicit false
set_option maxHeartbeats 690000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderSharedSourceStages

open_ipra
open LeanProofs.IPRA.Analysis
open CenteredGeometricPrimeMoment (Data hData)
open GammaEulerConstantName (mesh subst_mesh)
open GaussianCoefficientNameBounds (unit subst_unit)
open GaussianRootSchedule (binaryLength subst_binaryLength)
open PrimeRemainderDirectTwistedColumn (twistCost)
open PrimeRemainderGeometricHinge (lastCutoff)
open PrimeRemainderMeshChargePayment (chargeFloor chargeTarget inverseError)
open PrimeRemainderRationalEntrySchedule (coarseEntryPrice coarseFloor entryError entryPrecision)
open PrimeRemainderRationalNegativeRate (factorCost literalFactorCost)
open PrimeRemainderRationalRateGap (nodeGapCost)
open PrimeRemainderSharedEulerClocks
  (laterHarmonicHorizon laterLogClock laterRootFloor later_harmonic_at later_log_at later_root_floor_at)
open PrimeRemainderSharedScanSchedule
  (chartPrimePrecision ratioProgram sharedCoarseFloor sharedHorizon sharedRatio sharedTarget)
open PrimeRemainderZerothGridSchedule (cutoffExponent horizonRatio)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n m : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_horizonRatio (σ : Fin n → PTm m) (A r target : PTm n) :
    Syn.subst σ (horizonRatio A r target) =
      horizonRatio (Syn.subst σ A) (Syn.subst σ r) (Syn.subst σ target) := by
  let a := Syn.subst σ A
  let p := Syn.subst σ r
  let t := Syn.subst σ target
  change Syn.subst σ (two*(r+binaryLength (num 40*succ A)+binaryLength target)) =
    two*(p+binaryLength (num 40*succ a)+binaryLength t)
  simp only [a,p,t,PTm.subst_add,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero,PTm.subst_num,subst_binaryLength]

private theorem subst_nodeGapCost (σ : Fin n → PTm m) (A i : PTm n) :
    Syn.subst σ (nodeGapCost A i) = nodeGapCost (Syn.subst σ A) (Syn.subst σ i) := by
  let a := Syn.subst σ A
  let j := Syn.subst σ i
  change Syn.subst σ ((i*(i*(two*A)))*(num 3*A*A+A+A)+i*(num 3*A*A+A)) =
    (j*(j*(two*a)))*(num 3*a*a+a+a)+j*(num 3*a*a+a)
  simp only [a,j,PTm.subst_mul,PTm.subst_add,PTm.subst_num,PTm.subst_succ,PTm.subst_zero]

private theorem subst_twistCost (σ : Fin n → PTm m) : Syn.subst σ (twistCost : PTm n) = twistCost := by
  simp only [twistCost,CharacterCyclicRootMultiplication.cyclicProductBudget,
    CharacterRootWrappedProduct.wrapBudget,CharacterRootPhaseCutoffs.productBudget,
    PTm.subst_num,PTm.subst_mul,PTm.subst_add,PTm.subst_succ,PTm.subst_zero,subst_ap2,pw]

private theorem subst_coarse_entry (σ : Fin n → PTm m) (A Q i H e : PTm n) :
    Syn.subst σ (coarseEntryPrice A Q i H e) =
      coarseEntryPrice (Syn.subst σ A) (Syn.subst σ Q) (Syn.subst σ i) (Syn.subst σ H) (Syn.subst σ e) := by
  simp only [coarseEntryPrice,subst_nodeGapCost,PTm.subst_add,PTm.subst_mul,PTm.subst_succ,
    PTm.subst_zero,pw,subst_ap2,subst_unit]

private theorem subst_entry_precision (σ : Fin n → PTm m) (r C : PTm n) :
    Syn.subst σ (entryPrecision r C) = entryPrecision (Syn.subst σ r) (Syn.subst σ C) := by
  simp only [entryPrecision,entryError,subst_twistCost,subst_binaryLength,PTm.subst_num,PTm.subst_add,
    PTm.subst_mul,PTm.subst_succ,PTm.subst_zero]

private theorem subst_shared_ratio (σ : Fin n → PTm m) (A W D demand : PTm n) :
    Syn.subst σ (sharedRatio A W D demand) =
      sharedRatio (Syn.subst σ A) (Syn.subst σ W) (Syn.subst σ D) (Syn.subst σ demand) := by
  simp only [sharedRatio,sharedTarget,chartPrimePrecision,chargeTarget,subst_horizonRatio,subst_binaryLength,
    PTm.subst_num,PTm.subst_add,PTm.subst_mul,PTm.subst_succ]

private theorem subst_shared_floor (σ : Fin n → PTm m) (A Q K W demand : PTm n) :
    Syn.subst σ (sharedCoarseFloor A Q K W demand) =
      sharedCoarseFloor (Syn.subst σ A) (Syn.subst σ Q) (Syn.subst σ K) (Syn.subst σ W) (Syn.subst σ demand) := by
  unfold sharedCoarseFloor
  simp only [coarseFloor,literalFactorCost,factorCost,subst_coarse_entry,subst_entry_precision,subst_shared_ratio,chargeFloor,inverseError,
    cutoffExponent,chartPrimePrecision,subst_binaryLength,subst_nodeGapCost,subst_unit,
    PTm.subst_num,PTm.subst_add,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero,pw,subst_ap2]

/-- Choose the coarse grid denominator after the fine chart,
the center norm cap, and the independent cutoff demand. -/
def withLaterCoarseGrid (grid : Grid) (Q W demand SMin : PTm 1) : Grid :=
  { grid with denominator := succ (sharedCoarseFloor (pw grid.scale (num 3)) Q grid.order W demand+SMin) }

theorem later_coarse_at (grid : Grid) (Q W demand SMin : PTm 1) (x : PTm n) :
    let A := pw (scalarAt grid.scale x) (num 3)
    let S := scalarAt (withLaterCoarseGrid grid Q W demand SMin).denominator x
    Γ ⊢[PRAAx] le one S ⋏ le (scalarAt SMin x) S ⋏
      le (sharedCoarseFloor A (scalarAt Q x) (scalarAt grid.order x) (scalarAt W x) (scalarAt demand x)) S := by
  intro A S
  let F := sharedCoarseFloor A (scalarAt Q x) (scalarAt grid.order x) (scalarAt W x) (scalarAt demand x)
  have read : S = succ (F+scalarAt SMin x) := by
    simp only [S,F,A,withLaterCoarseGrid,scalarAt,subst_shared_floor,PTm.subst_add,
      PTm.subst_succ,PTm.subst_num,subst_ap2,pw]
  rw [read]
  exact .andI (Common.one_le_succ _) (.andI
    (le_trans (le_add_left _ _) (le_succ_self _)) (le_trans (le_add_right _ _) (le_succ_self _)))

structure Stages where
  horizon : PTm 1
  log : PTm 1
  rootFloor : PTm 1
  arithmeticHorizon : PTm 1

/-- All later source programs read the actual clipped cutoff, rather
than a separately chosen artificial prefix. -/
def stages (data : Data) (Q W demand u pMin fMin LMin : PTm 1) : Stages :=
  let grid := data.grid
  let A := pw grid.scale (num 3)
  let D := pw Q (succ grid.order)
  let w := chartPrimePrecision A D
  let R := ratioProgram grid Q W demand
  let C := unit (cutoffExponent A R)
  let e := entryPrecision (succ w) C
  let H := sharedHorizon grid Q W demand
  let X := lastCutoff grid (pred H)
  let p := laterLogClock data.arithmetic.modulus data.arithmetic.twist grid.scale Q X u e pMin
  let f := laterRootFloor A (A*Q) C e u fMin
  ⟨H,p,f,laterHarmonicHorizon p grid.denominator C D LMin⟩

/-- Set the original source's scan and harmonic fields to the
computed stages. The center and harmonic slope can then be read
on this exact common denominator. -/
def withSourceStages (data : Data) (Q W demand u pMin fMin LMin : PTm 1) : Data :=
  let s := stages data Q W demand u pMin fMin LMin
  let arithmetic := { data.arithmetic with
    cutoff := lastCutoff data.grid s.horizon
    mesh := mesh s.log
    horizon := s.arithmeticHorizon }
  { data with horizon := s.horizon, arithmetic := arithmetic }

/-- The configured factorial cutoff is the actual full geometric cutoff. -/
theorem source_cutoff_readback (data : Data) (Q W demand u pMin fMin LMin : PTm 1) :
    let g := withSourceStages data Q W demand u pMin fMin LMin
    hData g = g.arithmetic := rfl

private theorem stage_cap_at (grid : Grid) (Q W demand : PTm 1) (x : PTm n) :
    scalarAt (unit (cutoffExponent (pw grid.scale (num 3)) (ratioProgram grid Q W demand))) x =
      unit (cutoffExponent (pw (scalarAt grid.scale x) (num 3))
        (sharedRatio (pw (scalarAt grid.scale x) (num 3)) (scalarAt W x)
          (pw (scalarAt Q x) (succ (scalarAt grid.order x))) (scalarAt demand x))) := by
  simp only [scalarAt,ratioProgram,cutoffExponent,subst_shared_ratio,subst_unit,PTm.subst_mul,
    PTm.subst_succ,PTm.subst_num,pw,subst_ap2]

/-- Exact readback of all emitted source programs at the numerical
input used by the original literal model. -/
theorem source_stages_at (data : Data) (Q W demand u pMin fMin LMin : PTm 1) (x : PTm n) :
    let a := scalarAt data.grid.scale x
    let S := scalarAt data.grid.denominator x
    let K := scalarAt data.grid.order x
    let Q₀ := scalarAt Q x
    let A := pw a (num 3)
    let D := pw Q₀ (succ K)
    let w := chartPrimePrecision A D
    let R := sharedRatio A (scalarAt W x) D (scalarAt demand x)
    let C := unit (cutoffExponent A R)
    let e := entryPrecision (succ w) C
    let H := sharedHorizon data.grid Q W demand
    let X := scalarAt (lastCutoff data.grid (pred H)) x
    let p := laterLogClock (scalarAt data.arithmetic.modulus x) (scalarAt data.arithmetic.twist x)
      a Q₀ X (scalarAt u x) e (scalarAt pMin x)
    let f := laterRootFloor A (A*Q₀) C e (scalarAt u x) (scalarAt fMin x)
    let L := laterHarmonicHorizon p S C D (scalarAt LMin x)
    let s := stages data Q W demand u pMin fMin LMin
    let g := withSourceStages data Q W demand u pMin fMin LMin
    scalarAt s.log x = p ∧ scalarAt s.rootFloor x = f ∧ scalarAt s.arithmeticHorizon x = L ∧
      scalarAt g.arithmetic.mesh x = mesh p := by
  intro a S K Q₀ A D w R C e H X p f L s g
  let wCode := chartPrimePrecision (pw data.grid.scale (num 3)) (pw Q (succ data.grid.order))
  let CCode := unit (cutoffExponent (pw data.grid.scale (num 3)) (ratioProgram data.grid Q W demand))
  have Cread : scalarAt CCode x = C := stage_cap_at data.grid Q W demand x
  have wRead : scalarAt wCode x = w := by
    simp only [wCode,w,A,D,a,K,Q₀,chartPrimePrecision,scalarAt,subst_binaryLength,
      PTm.subst_add,PTm.subst_succ,PTm.subst_num,pw,subst_ap2]
  have eRead : scalarAt (entryPrecision (succ wCode) CCode) x = e := by
    change Syn.subst (fun _ => x) (entryPrecision (succ wCode) CCode) = e
    rw [subst_entry_precision,PTm.subst_succ]
    change entryPrecision (succ (scalarAt wCode x)) (scalarAt CCode x) = e
    rw [wRead,Cread]
  have log : scalarAt s.log x = p := by
    change scalarAt (laterLogClock data.arithmetic.modulus data.arithmetic.twist data.grid.scale Q
      (lastCutoff data.grid (pred H)) u (entryPrecision (succ wCode) CCode) pMin) x = p
    rw [later_log_at,eRead]
  have root : scalarAt s.rootFloor x = f := by
    change scalarAt (laterRootFloor (pw data.grid.scale (num 3)) (pw data.grid.scale (num 3)*Q)
      CCode (entryPrecision (succ wCode) CCode) u fMin) x = f
    rw [later_root_floor_at,Cread,eRead]
    simp only [f,A,a,Q₀,scalarAt,PTm.subst_mul,PTm.subst_num,subst_ap2,pw]
  have fact : scalarAt s.arithmeticHorizon x = L := by
    change scalarAt (laterHarmonicHorizon s.log data.grid.denominator CCode (pw Q (succ data.grid.order)) LMin) x = L
    rw [later_harmonic_at,log,Cread]
    simp only [L,D,Q₀,K,S,scalarAt,pw,PTm.subst_succ,subst_ap2]
  have meshRead : scalarAt g.arithmetic.mesh x = mesh p := by
    change Syn.subst (fun _ => x) (mesh s.log) = mesh p
    rw [subst_mesh]
    change mesh (scalarAt s.log x) = mesh p
    rw [log]
  exact ⟨log,root,fact,meshRead⟩

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderSharedSourceStages
