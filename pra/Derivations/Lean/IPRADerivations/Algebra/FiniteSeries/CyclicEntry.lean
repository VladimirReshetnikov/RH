import IPRADerivations.Algebra.FiniteSeries.CyclicTensorModel
import IPRADerivations.Algebra.FiniteSeries.RationalFourierCopies

/-! # Exact rational representatives of all entries of the cyclic Fourier table -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open MonicCoefficients
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot subst_weightedRoot weighted_root_lt)
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)

variable [Coefficients] [ModularCoefficients] [CoordinateCoefficients] [MonicCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

theorem cyclic_fourier_entry (p k m t K a h u : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hm : Γ ⊢[PRAAx] le two m) (hh : Γ ⊢[PRAAx] lt h m) (hu : Γ ⊢[PRAAx] lt u t) :
    let q := pw p k
    let M := fourierTable q m (weightedRoot q one one) zero t m (MonicBasis.basis q m one) K a
    Γ ⊢[PRAAx] clearedTable p k one m (rationalFourierEntry m K a h u) (entry (entry M h) u) := by
  intro q M
  let R := weightedRoot q one one
  let Z := MonicBasis.basis q m one
  have pos := le_trans Common.one_le_two hm
  have rel := weighted_root_lt q one m one (le_trans Common.one_le_two hq) pos
  have root := cyclic_packet_root q m hq hm
  exact cleared_power_basis_entry p k m R zero t Z K a h u hp hq pos rel root
    (fun j hj => generator_power q m R zero j hq hm rel hj) (CoordinateCoefficients.coordinate_scale _ _ _) hh hu

theorem cyclic_fourier_copy (p k m t K a w i j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hm : Γ ⊢[PRAAx] le two m)
    (hi : Γ ⊢[PRAAx] lt i (w*m)) (hj : Γ ⊢[PRAAx] lt j (t*w)) :
    let q := pw p k
    let M := fourierTable q m (weightedRoot q one one) zero t m (MonicBasis.basis q m one) K a
    Γ ⊢[PRAAx] clearedTable p k one m
      (entry (entry (rationalFourierCopies m t K a w) i) j)
      (entry (entry (copyMatrix q m t m w M) i) j) := by
  intro q M
  exact cleared_fourier_copies p k m t K a w M i j hp (CoordinateCoefficients.coordinate_zero _ _)
    (fun h u => cyclic_fourier_entry p k m t K a h u hp hq hm) hi hj

#print axioms cyclic_fourier_entry
#print axioms cyclic_fourier_copy

end LeanProofs.IPRA.Algebra.FiniteSeries
