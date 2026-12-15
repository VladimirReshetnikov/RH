import IPRADerivations.Algebra.FiniteSeries.CyclicEntry
import IPRADerivations.Algebra.FiniteSeries.CyclicGrid
import IPRADerivations.Algebra.FiniteSeries.CoordinateFourierGrid

/-! # Clearing the cyclic network at a prime power

Use the cyclic packet to realize the tensor. The rational input and
the row matrix can be fixed before the precision is chosen. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8200

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open MonicCoefficients
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot subst_weightedRoot weighted_root_lt)
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)

variable [Coefficients] [ModularCoefficients] [CoordinateCoefficients] [MonicCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

theorem cyclic_fourier_matrix (p k m L t K a w : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hm : Γ ⊢[PRAAx] le two m) (fit : Γ ⊢[PRAAx] le L (t*w)) :
    let q := pw p k
    let M := fourierTable q m (weightedRoot q one one) zero t m (MonicBasis.basis q m one) K a
    Γ ⊢[PRAAx] clearedMatrix p k m L (w*m) (rationalFourierCopies m t K a w)
      (copyMatrix q m t m w M) := by
  dsimp only [clearedMatrix]
  ipra_enter [hi] with [hp,hq,hm,fit] using [subst_prime,pw,subst_copyMatrix,subst_fourierTable,
    subst_weightedRoot,MonicBasis.subst_basis,subst_rationalFourierCopies]
  unfold clearedRow
  ipra_enter [hj] with [hp,hq,hm,fit,hi] using [subst_prime,pw,subst_copyMatrix,subst_fourierTable,
    subst_weightedRoot,MonicBasis.subst_basis,subst_rationalFourierCopies,subst_entry]
  exact cyclic_fourier_copy _ _ _ _ _ _ _ _ _ hp hq hm hi (lt_of_lt_of_le hj fit)

theorem cyclic_grid_lift [PackedMonicCoefficients] (p k m d L t K a w Y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hm : Γ ⊢[PRAAx] le two m) (fit : Γ ⊢[PRAAx] le L (t*w)) :
    let q := pw p k
    let R := weightedRoot q one one
    let U := coeffUnit q m R zero
    (Γ ⊢[PRAAx] scaledPrefix p k m R zero U (succ d) Y
      (scaledRationalSeries p k m R zero U d Y)) →
    (Γ ⊢[PRAAx] clearedWords p k p m d L (coordinateFourierGrid m d L t K a w Y)
      (cyclicGrid scaledRationalBody q d L t m K a w (pairT (pairT p k) Y))) := by
  intro q R U hy
  have pos := le_trans Common.one_le_two hm
  have h := le_trans Common.one_le_two hq
  have hr := weighted_root_lt q one m one h pos
  exact cleared_fourier_grid hp hq pos hr (cyclic_tensor_model q m hq hm)
    (unit_basis q m R zero hq pos hr)
    (unit_basis q m zero zero hq pos (pw_one_le h m))
    (cyclic_fourier_matrix p k m L t K a w hp hq hm fit) hy

#print axioms cyclic_fourier_matrix
#print axioms cyclic_grid_lift

end LeanProofs.IPRA.Algebra.FiniteSeries
