import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFrobenius
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingBinomialRoot
import IPRADerivations.Algebra.FiniteSeries.MonicSubstitution
import IPRADerivations.Algebra.FiniteSeries.FrobeniusScalars

/-! # The tower packet in the packed monic residue quotient

`monic_substitution` is stated for the abstract coefficient interface. Here it
is read with the scoped instances of this namespace (`coeffPower` is
`monicPower`, `coeffMul` is `monicMul`, `coeffScale` is `scalarVector`,
`coeffUnit` is `unit (monicPacket …)`). For a monic `f₀` of degree `a` with
scalar coefficients, `F = D·a`, and scalar units `U = u·e₀`, `V = v·e₀` with
`u·v ≡ 1 (mod q)`, the packet with relation `Y^F = pU − Low` and
`X = f₀(Y)` satisfies the four packet conditions of the existential clause of
`originalJet`: `1 ≤ F`, `R < q^F`, `monicPower q F R S X D = scalarVector q F p U`
and `monicMul q F R S U V = unit (monicPacket q F R S)` (`tower_packet`). -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (generatorRelation generator_relation_lt)
open Coefficients
open HeckeColengthResidueSums (scalarVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The four packet conditions of `originalJet` for the tower packet. -/
theorem tower_packet (q p F N A D a S u v : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F)
    (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hA : Γ ⊢[PRAAx] jetVanishAbove q F N (scalarImage q F N A) a)
    (top : Γ ⊢[PRAAx] entry (scalarImage q F N A) a ≐ MonicBasis.basis q F zero)
    (huv : Γ ⊢[PRAAx] rem (u * v) q ≐ one) :
    let U := scalarVector q F u (MonicBasis.basis q F zero)
    let V := scalarVector q F v (MonicBasis.basis q F zero)
    let R := generatorRelation q F (substitutionVector q F N A D (scalarVector q F p U))
    let X := towerEval q F R S (MonicBasis.basis q F one) N (scalarImage q F N A)
    Γ ⊢[PRAAx] le one F ⋏ lt R (pw q F) ⋏ (monicPower q F R S X D ≐ scalarVector q F p U) ⋏
      (monicMul q F R S U V ≐ unit (monicPacket q F R S)) := by
  intro U V R X
  have pos := le_trans Common.one_le_two hq
  have hF1 := le_trans Common.one_le_two hF
  have hR : Γ ⊢[PRAAx] lt R (pw q F) := generator_relation_lt q F _ pos
  have hZ : Γ ⊢[PRAAx] coeffScale q F one (coeffScale q F p U) ≐ coeffScale q F p U :=
    one_scaled q F p U pos
  have power := monic_substitution q F N A D a S (coeffScale q F p U) hq hF hFD size hA top hZ
  have unitUV : Γ ⊢[PRAAx] coeffMul q F R S (coeffScale q F u (MonicBasis.basis q F zero)) (coeffScale q F v (MonicBasis.basis q F zero)) ≐
      coeffUnit q F R S :=
    (mul_scaled_basis q F R S u v hq hF1 hR).eqTrans ((scale_rem q F _ _ pos).eqTrans
      ((scale_scalar_congr q F _ huv).eqTrans ((scale_one_basis q F R S hq hF1 hR).eqTrans
        (MonicCoefficients.unit_basis q F R S hq hF1 hR).eqSymm)))
  exact .andI hF1 (.andI hR (.andI power unitUV))

#print axioms tower_packet

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
