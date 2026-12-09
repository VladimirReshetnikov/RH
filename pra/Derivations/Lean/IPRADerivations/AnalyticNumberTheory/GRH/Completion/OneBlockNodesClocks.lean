import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OneBlockJoin
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WindowGuardsPole

/-!
# The kernel clock and the log clock of the joined continuation, raised to the window programs

`OneBlockJoin.one_block_contradiction` is stated for a grid `g`, a configuration `s₀` and programs
`c, T, P` of the datum; its base grid is `G₀ = joinGrid g s₀ c T P`, its anchor `R₀ = joinAnchor` and
its anchored grid `g'' = anchorGrid G₀ R₀`. The node comparison (`WindowGuardsPole.stage_window_guards`)
needs two clock bounds on `g''`:

  `windowLogClock g'' c T P x ≤ p ∸ (v + r)`       (`p` the log clock, `v + r` the clock of the anchor),
  `windowKernelClock g'' c T P K x ≤ q`             (`q` the kernel clock, `K = windowBound g'' x`).

## The two clocks are free in the join construction

* The kernel clock: every grid of the construction (`saturatedGrid`, `orderGrid`, `chosenGrid`,
  `oneGrid`, `blockGrid`, `anchorGrid`) is a `{ g with … }` update that does not touch the field
  `kernelClock`, so the kernel clock of `g''` is the kernel clock of `g`, a free field.
* The log clock: `p ∸ (v + r) ≥ logMin(s₀) + 1` (`OneBlockJoin.log_gap`), with the field `logMin` of
  the configuration free.

The two programs read only the shift `u/v`, the kernel numerator `j₀ = T·u·w` and the kernel
denominator `w` (through `windowBound`), the cap `c` and the programs `T, P` (through the backward
demands of the slack schedule, which read only the shift): they read neither `logMin` nor the kernel
clock. So there is no circularity, and the raised data below are honest programs of the datum:

* `logRaise g c T P = windowLogClock (saturatedGrid g T) c T P` and
  `logInputs g s₀ c T P = s₀` with `logMin := logMin(s₀) + logRaise g c T P`;
* `kernelRaise g c T P = windowKernelClock (saturatedGrid g T) c T P (windowBound (saturatedGrid g T))`
  and `kernelGrid g c T P = g` with `kernelClock := kernelClock(g) + kernelRaise g c T P`.

On the anchored grid of `joinGrid (kernelGrid g c T P) (logInputs g s₀ c T P) c T P` the window
programs are those of `saturatedGrid g T` (an identity of programs, checked by `show`).

## Results (arbitrary terms, arbitrary context)

* `log_clock_paid`: `windowLogClock g'' c T(x) P(x) x ≤ p ∸ (v + r)`;
* `kernel_clock_paid`: `windowKernelClock g'' c T(x) P(x) (windowBound g'' x) x ≤ q`.

Not proved here: nothing is assumed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneBlockNodesClocks

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedGammaWindowSelection.Grid (scalarAt)
open ContinuationAssembly (saturatedGrid)
open AnchoredChainGrid (anchorGrid anchor_clock_at)
open OneBlockJoin (joinGrid joinBound joinAnchor joinAnchored log_gap)
open WindowGuardsPole (windowLogClock subst_windowLogClock windowKernelClock subst_windowKernelClock
  windowBound subst_windowBound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The raised data -/

/-- The log clock program of the window guards, as a program of the datum. -/
def logRaise (g : Grid) (c T P : PTm 1) : PTm 1 := windowLogClock (saturatedGrid g T) c T P (var 0)

/-- The kernel clock program of the window guards at `K = windowBound`, as a program of the datum. -/
def kernelRaise (g : Grid) (c T P : PTm 1) : PTm 1 :=
  windowKernelClock (saturatedGrid g T) c T P (windowBound (saturatedGrid g T) (var 0)) (var 0)

/-- **The grid with the raised kernel clock** `q := q(g) + kernelRaise`. -/
def kernelGrid (g : Grid) (c T P : PTm 1) : Grid := { g with kernelClock := g.kernelClock+kernelRaise g c T P }

/-- **The configuration with the raised log floor** `logMin := logMin(s₀) + logRaise`. -/
def logInputs (g : Grid) (s₀ : Inputs) (c T P : PTm 1) : Inputs :=
  { s₀ with logMin := s₀.logMin+logRaise g c T P }

theorem log_raise_at (g : Grid) (c T P : PTm 1) (x : PTm n) :
    scalarAt (logRaise g c T P) x = windowLogClock (saturatedGrid g T) c (scalarAt T x) (scalarAt P x) x := by
  simp only [logRaise, scalarAt, subst_windowLogClock, Syn.subst_var]

theorem kernel_raise_at (g : Grid) (c T P : PTm 1) (x : PTm n) :
    scalarAt (kernelRaise g c T P) x =
      windowKernelClock (saturatedGrid g T) c (scalarAt T x) (scalarAt P x) (windowBound (saturatedGrid g T) x) x := by
  simp only [kernelRaise, scalarAt, subst_windowKernelClock, subst_windowBound, Syn.subst_var]

/-! ### The two clock bounds -/

/-- **The log clock pays the window programs** on the anchored grid of the raised configuration. -/
theorem log_clock_paid (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] le (windowLogClock (joinAnchored (kernelGrid g c T P) (logInputs g s₀ c T P) c T P) c
        (scalarAt T x) (scalarAt P x) x)
      (monus (scalarAt (joinAnchored (kernelGrid g c T P) (logInputs g s₀ c T P) c T P).logClock x)
        (scalarAt (joinAnchored (kernelGrid g c T P) (logInputs g s₀ c T P) c T P).gridClock x)) := by
  have gap := log_gap (Γ := Γ) (saturatedGrid (kernelGrid g c T P) T) (logInputs g s₀ c T P)
    (joinBound (kernelGrid g c T P) c T P) x
  have hm : scalarAt (logInputs g s₀ c T P).logMin x = scalarAt s₀.logMin x+windowLogClock (saturatedGrid g T) c (scalarAt T x) (scalarAt P x) x := by
    show scalarAt (s₀.logMin+logRaise g c T P) x = _
    rw [← log_raise_at g c T P x]
    simp only [scalarAt, PTm.subst_add]
  rw [hm] at gap
  rw [anchor_clock_at]
  show Γ ⊢[PRAAx] le (windowLogClock (saturatedGrid g T) c (scalarAt T x) (scalarAt P x) x) _
  exact le_trans (le_trans (le_add_left (windowLogClock (saturatedGrid g T) c (scalarAt T x) (scalarAt P x) x) (scalarAt s₀.logMin x)) (le_succ_self _)) gap

/-- **The kernel clock pays the window programs** on the anchored grid of the raised grid. -/
theorem kernel_clock_paid (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] le (windowKernelClock (joinAnchored (kernelGrid g c T P) (logInputs g s₀ c T P) c T P) c
        (scalarAt T x) (scalarAt P x) (windowBound (joinAnchored (kernelGrid g c T P) (logInputs g s₀ c T P) c T P) x) x)
      (scalarAt (joinAnchored (kernelGrid g c T P) (logInputs g s₀ c T P) c T P).kernelClock x) := by
  have hk : scalarAt (kernelGrid g c T P).kernelClock x = scalarAt g.kernelClock x+windowKernelClock (saturatedGrid g T) c (scalarAt T x) (scalarAt P x) (windowBound (saturatedGrid g T) x) x := by
    show scalarAt (g.kernelClock+kernelRaise g c T P) x = _
    rw [← kernel_raise_at g c T P x]
    simp only [scalarAt, PTm.subst_add]
  show Γ ⊢[PRAAx] le (windowKernelClock (saturatedGrid g T) c (scalarAt T x) (scalarAt P x) (windowBound (saturatedGrid g T) x) x) (scalarAt (kernelGrid g c T P).kernelClock x)
  rw [hk]
  exact le_add_left _ _

#print axioms log_clock_paid
#print axioms kernel_clock_paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneBlockNodesClocks
