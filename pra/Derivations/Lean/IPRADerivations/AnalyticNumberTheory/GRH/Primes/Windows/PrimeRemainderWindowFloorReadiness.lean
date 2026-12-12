import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderSharedEulerClocks
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderWindowSignedTransfer

/-! The common later harmonic clock can also pay the ordinary
integer rounding on both sources of the configured window. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderWindowFloorReadiness

open_ipra
open LeanProofs.IPRA.Analysis
open CenteredGeometricPrimeMoment (Data harmonicSlope withHarmonicSlope)
open CenteredGeometricPrimeWindow (matchingParameters)
open GammaEulerConstantName (mesh)
open GaussianRootSchedule (binaryLength binary_length_correct subst_binaryLength)
open PrimeRemainderGeometricHinge (lastCutoff)
open PrimeRemainderSharedEulerClocks (harmonic_horizon_payments laterHarmonicHorizon)
open PrimeRemainderWindowFloorPayment (meshBudget)
open PrimeRemainderWindowSignedTransfer (floorSourceReady)
open RationalHarmonicInterval (horizon)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Reserve only the binary length of the exact integer mesh budget
when selecting the later Euler stage. -/
def floorLogStage (grid : Grid) (x b : PTm n) : PTm n :=
  binaryLength (meshBudget grid x b)

/-- The term used to request the floor stage reads the same budget
after inserting the actual input of the common chart. -/
theorem floor_log_stage_at (grid : Grid) (b : PTm 1) (x : PTm n) :
    scalarAt (floorLogStage grid (var 0) b) x = floorLogStage grid x (scalarAt b x) := by
  simp only [floorLogStage,meshBudget,scalarAt,subst_binaryLength,pw,subst_ap2,PTm.subst_num,PTm.subst_succ,
    PTm.subst_zero,PTm.subst_mul,PTm.subst_add,Syn.subst_subst,Syn.subst_var]

theorem floor_mesh_payment (grid : Grid) (x b p : PTm n)
    (hp : Γ ⊢[PRAAx] le (floorLogStage grid x b) p) :
    Γ ⊢[PRAAx] le (meshBudget grid x b) (mesh p) := by
  ipra_le! with [(binary_length_correct (Γ := Γ) (meshBudget grid x b)).andE₁,
    pw_le_pw_exp Common.one_le_two hp] using [mesh, GammaEulerConstantName.unit, floorLogStage]

/-- Reserving `mesh p*S` in the same later horizon covers the
ordinary interval representation of the stored harmonic slope. -/
theorem shared_floor_horizon (p S C D LMin : PTm n)
    (reserve : Γ ⊢[PRAAx] le (mesh p*S) LMin) :
    let M := mesh p
    let L := laterHarmonicHorizon p S C D LMin
    Γ ⊢[PRAAx] le one M ⋏ le (horizon (succ S) S M) L ⋏
      le (M*pw two (two*(two*C))) L := by
  intro M L
  ipra_rcases harmonic_horizon_payments (Γ := Γ) p S C D LMin as ⟨_, hM, _, _, hG, _⟩
  exact .andI hM (.andI (by ipra_le! with [reserve] using [horizon, laterHarmonicHorizon, M, L]) hG)

/-- Exact readback of the harmonic slope stored by the source program. -/
theorem stored_slope_value (data : Data) (x : PTm n) :
    scalarAt (withHarmonicSlope data).logSlope x =
      harmonicSlope (scalarAt data.grid.scale x) (scalarAt data.grid.denominator x)
        (scalarAt data.arithmetic.mesh x) (scalarAt data.arithmetic.horizon x) := by
  simp only [withHarmonicSlope,harmonicSlope,scalarAt,PTm.subst_mul,PTm.subst_monus,subst_ap2,PTm.subst_num,
    PTm.subst_succ,PTm.subst_zero]

/-- Ordinary cutoff readiness also supplies the weaker arithmetic
guards used by the literal source and chosen moment. -/
theorem source_guards_of_floor_ready (data : Data) (x : PTm n)
    (ready : Γ ⊢[PRAAx] floorSourceReady data x) :
    let S := scalarAt data.grid.denominator x
    let M := scalarAt data.arithmetic.mesh x
    let L := scalarAt data.arithmetic.horizon x
    let X := scalarAt (lastCutoff data.grid data.horizon) x
    Γ ⊢[PRAAx] le one M ⋏ le (M*succ S) L ⋏ le (M*X) L ⋏
      le (M*pw two (two*(two*X))) L := by
  intro S M L X
  dsimp only [floorSourceReady] at ready
  ipra_rcases ready as ⟨mesh, hSlope, cheb, _⟩
  have cut : Γ ⊢[PRAAx] le X (pw two (two*(two*X))) := le_trans (le_succ_self X)
    (le_trans (RationalClosure.succ_le_two_pow X) (pw_le_pw_exp Common.one_le_two (by ipra_le!)))
  exact .andI mesh (.andI (by ipra_le! with [hSlope] using [horizon])
    (.andI (le_trans (mul_le_mul_left M cut) cheb) cheb))

/-- The ordinary rounding guards can use any later stored factorial
that already pays the source's harmonic block and prime cutoff. -/
theorem floor_source_at_paid_horizon (grid : Grid) (data : Data) (x b p : PTm n)
    (hp : Γ ⊢[PRAAx] le (floorLogStage grid x b) p)
    (meshRead : Γ ⊢[PRAAx] scalarAt data.arithmetic.mesh x ≐ mesh p)
    (hM : Γ ⊢[PRAAx] le one (scalarAt data.arithmetic.mesh x)) :
    let S := scalarAt data.grid.denominator x
    let M := scalarAt data.arithmetic.mesh x
    let L := scalarAt data.arithmetic.horizon x
    let X := scalarAt (lastCutoff data.grid data.horizon) x
    (Γ ⊢[PRAAx] le (horizon (succ S) S M) L) →
    (Γ ⊢[PRAAx] le (M*pw two (two*(two*X))) L) →
    (Γ ⊢[PRAAx] floorSourceReady (withHarmonicSlope data) x ⋏ le (meshBudget grid x b) M) := by
  intro S M L X hSlope hCheb
  exact .andI (.andI hM (.andI hSlope (.andI hCheb (stored_slope_value data x ▸ .eqRefl _))))
    (by ipra_le! with [meshRead, floor_mesh_payment grid x b p hp])

/-- Give either source of the exact configured window its harmonic
readiness and its integer floor mesh from the common later clock. -/
theorem configured_floor_source (grid : Grid) (horizonTerm : PTm 1) (data : Data)
    (x b p C D LMin : PTm n)
    (parameters : Γ ⊢[PRAAx] matchingParameters grid horizonTerm data x)
    (hp : Γ ⊢[PRAAx] le (floorLogStage grid x b) p)
    (meshRead : Γ ⊢[PRAAx] scalarAt data.arithmetic.mesh x ≐ mesh p)
    (horizonRead : Γ ⊢[PRAAx] scalarAt data.arithmetic.horizon x ≐
      laterHarmonicHorizon p (scalarAt grid.denominator x) C D LMin)
    (reserve : Γ ⊢[PRAAx] le (mesh p*scalarAt grid.denominator x) LMin)
    (cap : Γ ⊢[PRAAx] le (scalarAt (lastCutoff data.grid data.horizon) x) C) :
    Γ ⊢[PRAAx] floorSourceReady (withHarmonicSlope data) x ⋏
      le (meshBudget grid x b) (scalarAt data.arithmetic.mesh x) := by
  let S := scalarAt grid.denominator x
  let X := scalarAt (lastCutoff data.grid data.horizon) x
  let M := scalarAt data.arithmetic.mesh x
  let L := scalarAt data.arithmetic.horizon x
  ipra_rcases shared_floor_horizon p S C D LMin reserve as ⟨hMp, hSp, hCp⟩
  dsimp only [matchingParameters] at parameters
  ipra_rcases parameters as ⟨_, hs, _, _⟩
  have hM : Γ ⊢[PRAAx] le one M := by ipra_le! with [meshRead, hMp]
  have hSlope : Γ ⊢[PRAAx] le (horizon (succ (scalarAt data.grid.denominator x))
      (scalarAt data.grid.denominator x) M) L := by
    ipra_le! with [meshRead, hs, horizonRead, hSp] using [horizon]
  have hCheb : Γ ⊢[PRAAx] le (M*pw two (two*(two*X))) L := by
    ipra_le! with [meshRead, horizonRead, hCp, mul_le_mul_left (mesh p)
      (pw_le_pw_exp Common.one_le_two (show Γ ⊢[PRAAx] le (two*(two*X)) (two*(two*C)) by ipra_le! with [cap]))]
  exact floor_source_at_paid_horizon grid data x b p hp meshRead hM hSlope hCheb

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderWindowFloorReadiness
