import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealCover
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.DecayGridConcrete

/-! A real grid with explicit precision and horizon. The kernel
precision is determined by the path and the cap before fixing the
mesh. Only the harmonic horizon uses the largest actual window. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealProgram

open_ipra
open LeanProofs.IPRA.Analysis
open DecayGridConcrete (scalarAt_var)
open NodeArgumentsHarmonic (offsetRoom)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen sourceReady meshScale)
open RHContourRealBound (path)
open RHContourRealClocks (clocks largest finalCost)
open RHContourRealHorizon (tall)
open RHContourRealPath (start scale steps scale_positive)
open SignedGammaWindowSelection.Grid (scalarAt)
open WindowGuardsPole (windowLogClock windowKernelClock windowBound)

variable {Γ : List (Fm PTm 1)} (W E D c T P : PTm 1)

/-- Only the four path fields enter the two precision calculations. -/
private def frame (a p l H : PTm 1) : Grid where
  source :=
    { twist := zero
      modulus := one
      cutoff := zero
      mesh := GammaEulerConstantName.mesh l
      horizon := H }
  gridClock := a
  offset := zero
  logClock := l
  nearOrder := zero
  centerNeg := zero
  centerPos := zero
  barrierClock := zero
  kernelClock := p
  kernelNumerator := start W
  kernelDenominator := W
  shiftNumerator := one
  shiftDenominator := scale W E D

private def base := frame W E D zero zero zero zero

def floor : PTm 1 := finalCost (base W E D) c (var 0)
def kernel :=
  let h := base W E D
  windowKernelClock h c T P (windowBound h (var 0)) (var 0)
def logs := windowLogClock (base W E D) c T P (var 0)

variable (a p : PTm 1)

/-- Extra kernel precision also improves the logarithms used on the first disk. -/
def height :=
  let h := frame W E D a p (a+logs W E D c T P+p) zero
  let N := largest h c T P (var 0)
  meshScale h (var 0)*(nodeNum h (two*N) (var 0)+nodeDen h (var 0))

def grid := frame W E D a p (a+logs W E D c T P+p) (height W E D c T P a p)

theorem route (C : PTm 1) (hw : Γ ⊢[PRAAx] le one W) (he : Γ ⊢[PRAAx] le one E)
    (hd : Γ ⊢[PRAAx] le one D) (hc : Γ ⊢[PRAAx] le C E) :
    Γ ⊢[PRAAx] path (grid W E D c T P a p) (var 0) W C E D := by
  simp only [path,scalarAt_var]
  ipra_split! <;> first | assumption | exact .eqRefl _

theorem funded (hw : Γ ⊢[PRAAx] le one W) (he : Γ ⊢[PRAAx] le one E)
    (hd : Γ ⊢[PRAAx] le one D) (hP : Γ ⊢[PRAAx] le (floor W E D c) P)
    (hp : Γ ⊢[PRAAx] le (kernel W E D c T P) p) :
    Γ ⊢[PRAAx] clocks (grid W E D c T P a p) c T P (var 0) := by
  let h := grid W E D c T P a p
  have ready : Γ ⊢[PRAAx] sourceReady h (var 0) := by
    simp only [sourceReady,scalarAt_var]
    exact .andI (le_trans (le_add_right _ _) (le_add_right _ _)) (.andI (le_refl _) (.andI (scale_positive W E D hw he hd) (.eqRefl _)))
  have horizon : Γ ⊢[PRAAx] tall h (largest h c T P (var 0)) (var 0) := by
    unfold tall
    rw [scalarAt_var]
    exact le_refl _
  unfold clocks
  refine .andI ready (.andI ?_ (.andI ?_ (.andI ?_ (.andI horizon (.andI ?_ (.andI ?_ hP))))))
  · unfold offsetRoom
    rw [scalarAt_var]
    exact zero_le _
  · rw [scalarAt_var]
    exact le_refl _
  · rw [scalarAt_var]
    exact hw
  · rw [scalarAt_var,scalarAt_var]
    change Γ ⊢[PRAAx] le (logs W E D c T P) (monus (a+logs W E D c T P+p) a)
    ipra_rw [add_assoc a (logs W E D c T P) p,add_monus']
    exact le_add_right _ _
  · rw [scalarAt_var]
    exact hp

#print axioms route
#print axioms funded

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealProgram
