import IPRADerivations.Algebra.FiniteSeries.MonicCoefficients
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCoefficients
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingMonicBasis
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetExponential

/-! An explicit parameter with X^D = c in the packet for X^D − c.
This supplies one monic layer, independently of any comparison with a source series. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

scoped instance packetMonic : LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients where
  unit_basis := @MonicBasis.unit_basis
  basis_product := @MonicBasis.basis_product

#print axioms packetMonic

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.MonicBasis

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries (MonicCoefficients)
open scoped LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
open HeckeColengthResidueSums (scalarVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem generator_power (q D R S i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le two D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) (hi : Γ ⊢[PRAAx] lt i D) :
    Γ ⊢[PRAAx] monicPower q D R S (basis q D one) i ≐ basis q D i :=
  MonicCoefficients.generator_power q D R S i hq hD hR hi

theorem binomial_root (q D S c : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le two D) (hc : Γ ⊢[PRAAx] lt c q) :
    let R := rootOf q c
    Γ ⊢[PRAAx] monicPower q D R S (basis q D one) D ≐
      scalarVector q D c (unit (monicPacket q D R S)) :=
  MonicCoefficients.binomial_root q D S c hq hD hc

theorem parameter (p d D S : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hd : Γ ⊢[PRAAx] le one d) (hD : Γ ⊢[PRAAx] le two D) :
    let q := pw p (d+d)
    let R := rootOf q p
    let U := unit (monicPacket q D R S)
    Γ ⊢[PRAAx] le one D ⋏ lt R (pw q D) ⋏
      monicPower q D R S (basis q D one) D ≐ scalarVector q D p U ⋏ monicMul q D R S U U ≐ U :=
  MonicCoefficients.parameter p d D S hp hd hD

export LeanProofs.IPRA.AnalyticNumberTheory.ExponentialScales (inert_degree ramified_degree)

#print axioms parameter
#print axioms generator_power
#print axioms binomial_root

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.MonicBasis
