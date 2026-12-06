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
open GaussianCoefficientNameBounds (unit)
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
  have budget := (binary_length_correct (Γ := Γ) (meshBudget grid x b)).andE₁
  have scale : Γ ⊢[PRAAx] le (unit p) (mesh p) :=
    le_of_eq_add (d := num 3*unit p) (by change Γ ⊢[PRAAx] num 4*unit p ≐ unit p+num 3*unit p; ipra_ring)
  exact le_trans budget (le_trans (pw_le_pw_exp (Common.one_le_succ one) hp) scale)

/-- Reserving `mesh p*S` in the same later horizon covers the
ordinary interval representation of the stored harmonic slope. -/
theorem shared_floor_horizon (p S C D LMin : PTm n)
    (reserve : Γ ⊢[PRAAx] le (mesh p*S) LMin) :
    let M := mesh p
    let L := laterHarmonicHorizon p S C D LMin
    Γ ⊢[PRAAx] le one M ⋏ le (horizon (succ S) S M) L ⋏
      le (M*pw two (two*(two*C))) L := by
  intro M L
  let G := M*pw two (two*(two*C))
  have pays := harmonic_horizon_payments (Γ := Γ) p S C D LMin
  have tail : Γ ⊢[PRAAx] le (M*S) (G+(D+LMin)) :=
    le_trans reserve (le_trans (le_add_left LMin D) (le_add_left (D+LMin) G))
  have interval : Γ ⊢[PRAAx] le (horizon (succ S) S M) L :=
    le_congr (mul_add M (succ S) S).eqSymm (.eqRefl L) (add_le_add_left (M*succ S) tail)
  exact .andI pays.andE₂.andE₁ (.andI interval pays.andE₂.andE₂.andE₂.andE₂.andE₁)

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
  have mesh := ready.andE₁
  have slope : Γ ⊢[PRAAx] le (M*succ S) L :=
    le_trans (mul_le_mul_left M (le_add_right (succ S) S)) ready.andE₂.andE₁
  have range : Γ ⊢[PRAAx] le X (two*(two*X)) := by
    have twice : Γ ⊢[PRAAx] le X (two*X) :=
      le_congr (one_mul X) (.eqRefl _) (mul_le_mul_right X Common.one_le_two)
    exact le_trans twice (mul_le_mul_left two twice)
  have cut := le_trans (le_succ_self X)
    (le_trans (RationalClosure.succ_le_two_pow X) (pw_le_pw_exp Common.one_le_two range))
  have cheb := ready.andE₂.andE₂.andE₁
  exact .andI mesh (.andI slope (.andI (le_trans (mul_le_mul_left M cut) cheb) cheb))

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
  have slope : Γ ⊢[PRAAx] scalarAt (withHarmonicSlope data).logSlope x ≐
      harmonicSlope (scalarAt data.grid.scale x) S M L := by
    rw [stored_slope_value]
    exact .eqRefl _
  exact .andI (.andI hM (.andI hSlope (.andI hCheb slope)))
    (le_congr (.eqRefl _) meshRead.eqSymm (floor_mesh_payment grid x b p hp))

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
  have pays := shared_floor_horizon p S C D LMin reserve
  have hs := parameters.andE₂.andE₁
  have hM := le_congr (.eqRefl one) meshRead.eqSymm pays.andE₁
  have left : Γ ⊢[PRAAx] horizon (succ S) S (mesh p) ≐
      horizon (succ (scalarAt data.grid.denominator x)) (scalarAt data.grid.denominator x) M :=
    congrMul meshRead.eqSymm (congrAdd (congrSucc hs) hs)
  have hSlope := le_congr left horizonRead.eqSymm pays.andE₂.andE₁
  have payment := le_trans (mul_le_mul_left (mesh p)
    (pw_le_pw_exp (Common.one_le_succ one) (mul_le_mul_left two (mul_le_mul_left two cap)))) pays.andE₂.andE₂
  have hCheb : Γ ⊢[PRAAx] le (M*pw two (two*(two*X))) L :=
    le_congr (congrMul meshRead.eqSymm (.eqRefl _)) horizonRead.eqSymm payment
  exact floor_source_at_paid_horizon grid data x b p hp meshRead hM hSlope hCheb

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderWindowFloorReadiness
