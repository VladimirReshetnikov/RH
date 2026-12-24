import IPRADerivations.Algebra.FiniteAlgebra.CyclicSignedCoordinate
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonProbeZero
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonProfileTests

/-! # Contradiction from positive profile tests on the weighted probe

The translated tests force the probe coordinate to vanish. It still
vanishes after multiplication by the chosen weight and the degree sign,
whereas the profile tests make this same coordinate strictly positive. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.Analysis
open CyclicRing (times ofVector coord_scale_zero coord_scalar_power_zero)
open CyclicWeightedDilation (probe)
open NewtonUnitMatrix (tests)
open Ramanujan (rationalProjector)
open RationalAlgebra (minusOne)
open RationalDivision (rationalEq_of_eq)
open RationalOrderLaws (not_positive_of_rationalEq_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N m h t x T : PTm n} {f : PTm 2}

theorem reject_signed_probe {k : PTm n} (hn : Γ ⊢[PRAAx] le two N)
    (ht : Γ ⊢[PRAAx] gcd t N ≐ one) (rows : Γ ⊢[PRAAx] tests f N m x)
    (fixed : ofVector Γ N (rationalProjector N) * ofVector Γ N T = ofVector Γ N T)
    (p : Γ ⊢[PRAAx] test N
      (times N (rationalScale N (inst2 f t x) (probe N T f t x)) (signPower N k))
      (projected N m)) : Γ ⊢[PRAAx] Fm.bot := by
  have hp := le_trans Common.one_le_two hn
  have hz := coord_scale_zero (inst2 f t x) (c := zero) hp (probe_zero hn ht rows fixed)
  exact not_positive_of_rationalEq_zero
    (rationalEq_of_eq (coord_scalar_power_zero minusOne k hp hz)) p

theorem reject_odd (hn : Γ ⊢[PRAAx] le two N) (ht : Γ ⊢[PRAAx] gcd t N ≐ one)
    (rows : Γ ⊢[PRAAx] tests f N (one + two*h) x)
    (fixed : ofVector Γ N (rationalProjector N) * ofVector Γ N T = ofVector Γ N T)
    (p : Γ ⊢[PRAAx] profileTests N h (rationalScale N (inst2 f t x) (probe N T f t x))) :
    Γ ⊢[PRAAx] Fm.bot :=
  reject_signed_probe hn ht rows fixed (positive_odd hn p)

theorem reject_even (hn : Γ ⊢[PRAAx] le two N) (ht : Γ ⊢[PRAAx] gcd t N ≐ one)
    (rows : Γ ⊢[PRAAx] tests f N (succ (one + two*h)) x)
    (fixed : ofVector Γ N (rationalProjector N) * ofVector Γ N T = ofVector Γ N T)
    (p : Γ ⊢[PRAAx] profileTests N h
      (times N (rationalScale N (inst2 f t x) (probe N T f t x)) (skew N))) :
    Γ ⊢[PRAAx] Fm.bot :=
  reject_signed_probe hn ht rows fixed (positive_even hn p)

#print axioms reject_signed_probe
#print axioms reject_odd
#print axioms reject_even

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized
