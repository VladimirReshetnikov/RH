import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderSharedSourceGuards
import IPRADerivations.Analysis.LinearAlgebra.Cofactors.Minors.RationalCofactorMinorBounds

/-! The two original sources may keep their own Euler clocks while
using the same factorial denominator in the integer selection. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderSharedHarmonicHorizon

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open CenteredGeometricPrimeMoment (Data)
open PrimeRemainderSharedSourceStages (Stages)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Retain the source's mesh and exact geometric cutoff with a new
common factorial argument. The subsequent center readback uses this
argument when rounding and setting the stored harmonic slope. -/
def withArithmeticHorizon (data : Data) (L : PTm 1) : Data :=
  { data with arithmetic := { data.arithmetic with horizon := L } }

/-- The two sources retain their own harmonic meshes and share the
factorial of a common argument that exceeds both initial requirements. -/
def commonHorizon (left right : Stages) : PTm 1 := left.arithmeticHorizon+right.arithmeticHorizon

theorem common_horizon_at (left right : Stages) (x : PTm n) :
    let L := scalarAt (commonHorizon left right) x
    Γ ⊢[PRAAx] le (scalarAt left.arithmeticHorizon x) L ⋏ le (scalarAt right.arithmeticHorizon x) L := by
  intro L
  have read : L = scalarAt left.arithmeticHorizon x+scalarAt right.arithmeticHorizon x := by
    simp only [L,commonHorizon,scalarAt,PTm.subst_add]
  rw [read]
  exact .andI (le_add_right _ _) (le_add_left _ _)

/-- All harmonic horizon gates can be moved together to the common
factorial argument, including the center's divisibility-scale payment. -/
theorem later_harmonic_payments (M S C D L H : PTm n)
    (later : Γ ⊢[PRAAx] le L H)
    (paid : Γ ⊢[PRAAx] le (M*succ S) L ⋏ le (M*C) L ⋏
      le (M*pw two (two*(two*C))) L ⋏ le D (fact L)) :
    Γ ⊢[PRAAx] le (M*succ S) H ⋏ le (M*C) H ⋏
      le (M*pw two (two*(two*C))) H ⋏ le D (fact H) := by
  exact .andI (le_trans paid.andE₁ later) (.andI (le_trans paid.andE₂.andE₁ later)
    (.andI (le_trans paid.andE₂.andE₂.andE₁ later)
      (le_trans paid.andE₂.andE₂.andE₂ (RationalCofactorMinorBounds.factorial_mono L H later))))

/-- Joining the horizons makes the actual stored factorial factors
of the two sources definitionally identical on the original input. -/
theorem common_factorial_at (left right : Data) (s t : Stages) (x : PTm n) :
    Γ ⊢[PRAAx] fact (scalarAt (withArithmeticHorizon left (commonHorizon s t)).arithmetic.horizon x) ≐
      fact (scalarAt (withArithmeticHorizon right (commonHorizon s t)).arithmetic.horizon x) := .eqRefl _

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderSharedHarmonicHorizon
