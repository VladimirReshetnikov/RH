import IPRADerivations.Algebra.FiniteSeries.CoordinateMatrixProduct
import IPRADerivations.Algebra.FiniteSeries.RationalFourierCopies
import IPRADerivations.Algebra.FiniteSeries.RationalInput
import IPRADerivations.Algebra.FiniteAlgebra.CyclicTensor

/-! # A rational series evaluated on disjoint cyclic Fourier matrices

The table uses the cyclic tensor, a basis of size m and a rational
scalar input. All precision data belongs to the comparison theorem. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7600

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients CoordinateCoefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowMultiplicity (digitRows subst_digitRows)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coordinateFourierGrid (m d L t K a w Y : PTm n) :=
  coordinateMatrixProduct (cyclicTensor m) m d L (w*m) (rationalFourierCopies m t K a w)
    (rationalInput m d Y)
ipra_subst coordinateFourierGrid [subst_coordinateMatrixProduct,subst_cyclicTensor,
  subst_rationalFourierCopies,subst_rationalInput]

variable [Coefficients] [CoordinateCoefficients]

theorem cleared_input_series {p k m R S d Y B : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hm : Γ ⊢[PRAAx] le one m) (hr : Γ ⊢[PRAAx] lt R (pw (pw p k) m))
    (unit : Γ ⊢[PRAAx] coeffUnit (pw p k) m R S ≐ digitRows (pw p k) m (pw (pw p k) zero))
    (hy : Γ ⊢[PRAAx] scaledPrefix p k m R S (coeffUnit (pw p k) m R S) (succ d) Y B) :
    Γ ⊢[PRAAx] clearedSeries p k p m d (rationalInput m d Y) B := by
  unfold clearedSeries
  ipra_enter [hi] with [hp,hq,hm,hr,unit,hy] using [subst_prime,subst_coeffUnit,subst_digitRows,
    subst_scaledPrefix,subst_rationalInput,pw]
  exact cleared_rational_input _ _ _ _ _ _ _ _ _ hp hq hm hr unit (coordinate_scale _ _)
    (Common.le_of_lt_succ hi) hy

theorem cleared_fourier_grid {p k m R S d L t K a w Y B M : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hm : Γ ⊢[PRAAx] le one m) (hr : Γ ⊢[PRAAx] lt R (pw (pw p k) m))
    (ht : Γ ⊢[PRAAx] tensorModel (pw p k) m R S (cyclicTensor m))
    (unit : Γ ⊢[PRAAx] coeffUnit (pw p k) m R S ≐ digitRows (pw p k) m (pw (pw p k) zero))
    (base : Γ ⊢[PRAAx] coeffUnit (pw p k) m zero zero ≐ digitRows (pw p k) m (pw (pw p k) zero))
    (hw : Γ ⊢[PRAAx] clearedMatrix p k m L (w*m) (rationalFourierCopies m t K a w) M)
    (hy : Γ ⊢[PRAAx] scaledPrefix p k m R S (coeffUnit (pw p k) m R S) (succ d) Y B) :
    Γ ⊢[PRAAx] clearedWords p k p m d L (coordinateFourierGrid m d L t K a w Y)
      (matrixProduct (pw p k) m R S d L (w*m) M B) := by
  have basis := cleared_basis p k (pw p k) m zero hp hq
  exact cleared_matrix_product hp hq hm hr ht (cleared_table_congr (.eqRefl _) unit basis)
    (cleared_table_congr (.eqRefl _) base basis) hw (cleared_input_series hp hq hm hr unit hy)

#print axioms cleared_input_series
#print axioms cleared_fourier_grid

end LeanProofs.IPRA.Algebra.FiniteSeries
