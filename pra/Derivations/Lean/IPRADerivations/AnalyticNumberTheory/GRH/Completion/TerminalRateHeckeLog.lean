import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Moduli.HarmonicBinaryLength
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeVolume

/-! # Reading the archimedean estimate in the single-lift comparison

The binary charge covers the squared logarithm at any harmonic mesh.
Clearing its denominator before comparison preserves the sign and the
coefficient of the direction amount. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open PrimeRemainderHarmonicBound (logNum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem arch_log (T f m b M F : PTm n) :
    let G := logNum M F b
    Γ ⊢[PRAAx] le (T*f*m*b*(G*G)) (arch T f m b*(F*F)) :=
  le_congr (.eqRefl _) (mul_assoc _ _ _).eqSymm
    (mul_le_mul_left (T*f*m*b) (HarmonicBinaryLength.square_le_digits M F b))

theorem lift_log (T f m b N r k β Δ M F : PTm n) :
    let G := logNum M F b
    let A := T*f*m*b*(G*G)
    Γ ⊢[PRAAx] zle
      (ZT.ofNat (num 3*A+r*β*(F*F))+
        ZT.ofNat (F*F)*(ZT.ofNat (num 10*m*N*T)+ZT.ofNat k*(ZT.ofNat (num 6*β)-ZT.ofNat Δ)))
      (ZT.ofNat (F*F)*lift T f m b N r k β Δ) := by
  dsimp only [lift]
  ipra_zle 3*sl (arch_log T f m b M F)

#print axioms arch_log
#print axioms lift_log

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
