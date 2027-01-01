import IPRADerivations.Analysis.Integration.Gaussian.Fillings.GaussianFillingNodeGrid
import IPRADerivations.Analysis.Integration.Gaussian.Bounds.GaussianMatrixObservation

/-! # Integrated gain of the normalized filling action

The mass reserve depends on the number of complex coordinates
and the splitting parameter. The degree of the determinant action
and the scalar approximation precision do not affect this reserve. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.Analysis.GaussianFillingNode

open_ipra
open GaussianCoefficientNameBounds (unit)
open GaussianGridMatrix (grid grid_positive)
open GaussianMatrixEnergy (squaredGain)
open GaussianRationalMetric (squaredTolerance)
open RationalArithmetic (multiply)

open GaussianFillingAction (coordinateCount dimensions assignedDimensions radialFactor radialFactor_nonnegative)
open GaussianRadialSplit (scale scale_positive)
open ComplexLogarithmRemainder (normSq)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers (covers)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingProductAction (fillingValid retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {D F d M y N v B L T U : PTm n} {g σ τ : PTm 2}

theorem grid_bound (k extra p xπ : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hn : Γ ⊢[PRAAx] dimensions D d N) (hf : Γ ⊢[PRAAx] dimensions F M N)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D F d y)
    (ht : Γ ⊢[PRAAx] le one T) (hu : Γ ⊢[PRAAx] le one U) (hl : Γ ⊢[PRAAx] le one L)
    (hb : Γ ⊢[PRAAx] le one B)
    (inverse : Γ ⊢[PRAAx] Permutation.invAll σ τ (coordinateCount F M) v)
    (scalar : Γ ⊢[PRAAx] le (normSq (fstT v) * U) (T * (B*B))) :
    let H := scale L
    let J := coordinateCount F M
    let m := retainedFillingCount D d
    let R := radialFactor g D d M N y T U L
    let q := grid H J k extra xπ
    let args := parameters D F d M y v B q.denominator L p q.mesh q.span
    Γ ⊢[PRAAx] squaredGain (q.sample (matrixBody g σ) J args m m) m m
      (multiply R (squaredTolerance (pw H J*unit k+one) (unit k))) := by
  intro H J m R q args
  ipra_rcases grid_positive (Γ := Γ) H J k extra xπ as ⟨hw,he⟩
  exact GaussianGridMatrix.operator_bound (matrixBody g σ) topBody denBody
    H J k extra args xπ args m m R (scale_positive L)
    (radialFactor_nonnegative g D d M N y T hu hl)
    (grid_tests p q.span hd hn hf c h ht hu hl hb he hw inverse scalar)

#print axioms grid_bound

end LeanProofs.IPRA.Analysis.GaussianFillingNode
