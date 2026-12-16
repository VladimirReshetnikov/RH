import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalSquarePrice
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSchurMass

/-! # Checking the coefficients of a projected sum by natural inequalities -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.Analysis.SchurSum

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianRationalSyntheticBounds (subst_natCode)
open RationalArgmin (subst_rationalLE)
open RationalArithmetic (subst_multiply)
open RationalEnergyComparison (square_price)
open RationalIndependentColumns (isometries)
open RationalMatrixAlgebra (matEq matMul)
open RationalMetricTraceInequalities (schurScalars)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {H m L Q Z : PTm n}

def prices (s : SchurSum n) :=
  let x := inst2 s.c (var 0) (Syn.shift s.w)
  let a := inst2 s.W (var 0) (Syn.shift s.y)
  let b := inst2 s.V (var 0) (Syn.shift s.z)
  Fm.all (lt (var 0) (Syn.shift s.N) ⟶
    le (Syn.shift s.D*pw (zabs (numeratorOf x)) two) (a*b*Syn.shift s.R*pw (denominatorOf x) two))

theorem of_prices (s : SchurSum n)
    (pos : Γ ⊢[PRAAx] le one s.D)
    (iso : Γ ⊢[PRAAx] isometries s.F H s.N m s.x)
    (coeff : Γ ⊢[PRAAx] s.prices)
    (eq : Γ ⊢[PRAAx] matEq (matMul (matMul L (s.value m) m m m) Q m m m) Z m m) :
    Γ ⊢[PRAAx] s.represents H m L Q Z := by
  refine .andI pos (.andI iso (.andI ?_ eq))
  unfold schurScalars
  ipra_enter [hi] using [subst_rationalLE,subst_natCode,subst_multiply,subst_inst2]
  exact square_price (coeff.allOpen.wk.impE hi)

#print axioms of_prices

end LeanProofs.IPRA.Analysis.SchurSum
