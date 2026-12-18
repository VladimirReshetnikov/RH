import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTowerPacket
import IPRADerivations.Algebra.FiniteSeries.ResidueInclusion

/-! # The residue field in the packed monic residue quotient

`residue_inclusion` read with the scoped instances of this namespace: for a
prime `p`, a monic `f₀` of degree `a ≥ 2` with coefficients `A` and
`F = D·a`, evaluation at `w = Y^(p^m)` (`p^m ≥ D`) is a coefficient
homomorphism from the field packet of `k = 𝔽_p[w]/(f₀)` into the packed monic
quotient `𝔽_p[Y]/(f₀(Y)^D) = k[X]/(X^D)` (`residue_packet`). This is the
inclusion of constants of the repair by the residue field, in the coefficient
representation of the Fourier contraction. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (generatorRelation)
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem residue_packet (p F N A D a S S0 m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F)
    (size : Γ ⊢[PRAAx] lt (succ F) N) (ha : Γ ⊢[PRAAx] le two a) (haN : Γ ⊢[PRAAx] le (succ a) N)
    (hA : Γ ⊢[PRAAx] jetVanishAbove p F N (scalarImage p F N A) a)
    (top : Γ ⊢[PRAAx] entry (scalarImage p F N A) a ≐ MonicBasis.basis p F zero)
    (hA1 : Γ ⊢[PRAAx] entry A a ≐ one) (hm : Γ ⊢[PRAAx] le D (pw p m)) :
    let R := generatorRelation p F (substitutionVector p F N A D (coeffZero p F))
    let w := monicPower p F R S (MonicBasis.basis p F one) (pw p m)
    let R0 := generatorRelation p a (residueVector p a A)
    Γ ⊢[PRAAx] coeffHom packedEvalBody p a R0 S0 p F R S (packedEvalData p F R S w a) :=
  residue_inclusion p F N A D a S S0 m hp hF hFD size ha haN hA top hA1 hm

#print axioms residue_packet

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
