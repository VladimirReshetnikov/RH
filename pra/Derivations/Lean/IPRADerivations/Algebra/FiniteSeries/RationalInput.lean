import IPRADerivations.Algebra.FiniteAlgebra.RationalLinear
import IPRADerivations.Algebra.FiniteSeries.RationalRootPrefix
import IPRADerivations.Algebra.FiniteSeries.Indeterminate

/-! # Rational scalar inputs in a finite algebra

Place each coefficient in the first coordinate. When that coordinate is
the unit, the modular series at the unit represents the same input with
degree i cleared by p^i. Only the scaled coefficient needs to be integral. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7600

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (scalarVector)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowMultiplicity (digitRows)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode subst_sequence)
open LeanProofs.IPRA.Analysis.RationalArithmetic (multiply)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticBounds (natCode)
open LeanProofs.IPRA.Analysis.RationalPrimeDivisibility (scalarResidue scalar_residue)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def inputBody : PTm 2 :=
  let m := fstT (var 1)
  rationalScale m (entry (sndT (var 1)) (var 0)) (rationalBasis m zero)

def rationalInput (m d Y : PTm n) :=
  sequence inputBody (succ d) (pairT m Y)
ipra_subst rationalInput [subst_sequence]

theorem rational_input_at (m d Y i : PTm n) (hi : Γ ⊢[PRAAx] le i d) :
    Γ ⊢[PRAAx] entry (rationalInput m d Y) i ≐
      rationalScale m (entry Y i) (rationalBasis m zero) := by
  refine (sequence_decode _ (Common.lt_succ_of_le hi)).eqTrans ?_
  ipra_eval [inputBody,subst_rationalScale,subst_entry,subst_rationalBasis]

theorem cleared_rational_input [Coefficients] (p k m R S d Y B i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hm : Γ ⊢[PRAAx] le one m) (hr : Γ ⊢[PRAAx] lt R (pw (pw p k) m))
    (unit : Γ ⊢[PRAAx] coeffUnit (pw p k) m R S ≐ digitRows (pw p k) m (pw (pw p k) zero))
    (scale : ∀ a A : PTm n, coeffScale (pw p k) m a A = scalarVector (pw p k) m a A)
    (hi : Γ ⊢[PRAAx] le i d)
    (hy : Γ ⊢[PRAAx] scaledPrefix p k m R S (coeffUnit (pw p k) m R S) (succ d) Y B) :
    Γ ⊢[PRAAx] clearedTable p k (pw p i) m (entry (rationalInput m d Y) i)
      (entry B i) := by
  let q := pw p k
  have hY := scaled_prefix_at hy (Common.lt_succ_of_le hi)
  have e := hY.andE₂.eqTrans
    (scalar_right_congr q m (scalarResidue p k (multiply (natCode (pw p i)) (entry Y i)))
      ((coeff_unit_power q m R S i hq hm hr).eqTrans unit))
  rw [scale] at e
  ipra_rw [rational_input_at m d Y i hi,e] using [subst_clearedTable]
  have h := cleared_scale _ _ _ _ _ _ _ _ _ hp (scalar_residue p k _ hp hY.andE₁)
    (cleared_basis p k q m zero hp hq)
  ipra_rw [Common.mul_one_right] at h using [subst_clearedTable]
  exact h

#print axioms rational_input_at
#print axioms cleared_rational_input

end LeanProofs.IPRA.Algebra.FiniteSeries
