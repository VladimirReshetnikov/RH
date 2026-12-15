import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.BlockSelection
import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.PowerSums

/-! # Integrality at a selected term of a graded power sum -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Analysis.GradedExponential

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ExponentialScales (scales)
open RationalDeterminantPrimeIntegral (integral integral_multiply)
open private integral_congr from
  IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral

theorem graded_eq_congr {n : ℕ} {Γ : List (Fm PTm n)} {p W D I g z a b : PTm n}
    (hg : Γ ⊢[PRAAx] g ≐ a) (hz : Γ ⊢[PRAAx] z ≐ b)
    (h : Γ ⊢[PRAAx] gradedEquations p W D I a b) :
    Γ ⊢[PRAAx] gradedEquations p W D I g z := by
  ipra_rw [hg,hz] using [subst_gradedEquations]
  exact h

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem power_integral_at (p W D I C V T i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hW : Γ ⊢[PRAAx] le one W)
    (hI : Γ ⊢[PRAAx] le I D) (hs : Γ ⊢[PRAAx] scales p D I C)
    (hi : Γ ⊢[PRAAx] lt i T) (hw : Γ ⊢[PRAAx] integral p (powerScalar (entry V i)))
    (grades : Γ ⊢[PRAAx] gradedList p W D I (fstT (entry (gradeTable p V T) i))
      (sndT (entry (selectedTable p W D V T) i)) (sndT (entry (gradeTable p V T) i))) :
    Γ ⊢[PRAAx] integral p (inst2 powerBody i (powerData p W D V)) := by
  refine integral_congr _ ((power_term_at p W D V T i hp hW hs.andE₁ hi).eqTrans
    (expansion_body_at _ _ _ _ _ _)) ?_
  exact integral_multiply _ _ _ hp (picked_integral p W D V T i hp hi hw)
    (graded_exponential_integral _ _ _ _ _ _ _ _ hp hW hs hI grades)

#print axioms graded_eq_congr
#print axioms power_integral_at

end LeanProofs.IPRA.Analysis.GradedExponential
