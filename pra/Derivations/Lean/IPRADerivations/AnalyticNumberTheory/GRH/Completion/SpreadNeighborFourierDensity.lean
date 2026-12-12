import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborFourierCount

/-! Apply the finite Fourier counter before summing over compact
classes. Each class uses its own modulus and precision, and the
actual stored automorphism weight is retained. -/

set_option autoImplicit false
set_option maxHeartbeats 150000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open SpreadNeighborTraceFamily (Family)
open SpreadNeighborBox (counter counter_exact)
open SpreadMassOrbit (mass)
open SpreadMassFormula (subst_lower)
open SpreadNeighborShellSampling (credit credit_at density)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def fourierCount (A : Program) (Z : Family) (radius : PTm 1) :=
  counter (A.unscaled Z) radius

theorem fourier_mass (A : Program) (Z : Family) (radius : PTm 1) (y : PTm n) :
    let W := A.compact.weights
    let N := inst1 A.compact.counts y
    Γ ⊢[PRAAx] mass (credit W (A.fourierCount Z radius)) N y ≐
      mass (credit W (A.naturalCount Z radius)) N y := by
  dsimp only [mass]
  apply sum_congr_bounded
  ipra_enter [_ht] using [subst_inst1]
  rw [credit_at,credit_at]
  exact congrMul (.eqRefl _) (counter_exact (A.unscaled Z) radius _ _)

theorem density_of_fourier (A : Program) (Z : Family) (radius : PTm 1) (p i f x D a : PTm n)
    (v : Γ ⊢[PRAAx] density A.compact (A.fourierCount Z radius) p i f x D a) :
    Γ ⊢[PRAAx] density A.compact (A.naturalCount Z radius) p i f x D a := by
  dsimp only [density]
  ipra_rw [← A.fourier_mass Z radius (pairT (succ i) x)] using [subst_lower]
  exact v

#print axioms density_of_fourier

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
