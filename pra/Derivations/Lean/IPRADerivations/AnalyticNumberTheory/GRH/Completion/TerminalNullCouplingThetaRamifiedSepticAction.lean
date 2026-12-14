import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedUnitPacket
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedSepticCoefficient
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaDescendedAction
import IPRADerivations.Algebra.DividedPowers.DescendedSepticScalars

/-! # The ramified scalar action at seven

Take the square root with residue two and speed −Xᴵ. Their
constant tables have exactly the values required by the
degree-seven motion and Frobenius calculations. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Primes (prime)
open Coefficients
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Algebra.DividedPowers
open LeanProofs.IPRA.Algebra.DividedPowers.TableRing
open RationalMap
open LeanProofs.IPRA.PTm (num)
open BertrandCertificate (prime_7)
open ModularArithmetic (primePowerInverse odd_power)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem ramified_septic_action (k D I R S U V d : PTm n)
    (hd : Γ ⊢[PRAAx] le one d)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw (num 7) k) (num 7) D I R S U V)
    (index : Γ ⊢[PRAAx] succ I ≐ num 7) (dim : Γ ⊢[PRAAx] D ≐ I*two)
    (sign : let q := pw (num 7) k
      Γ ⊢[PRAAx] U ≐ scalarVector q D (pred q) (unit (monicPacket q D R S))) :
    let p : PTm n := num 7
    let q := pw p k
    let ρ := generatorPower q D R S I
    let a := ramifiedSepticCoefficient k D R S ρ
    let W := halfComplement q D R S ρ
    let z := ramifiedAction q D I R S (actionScalar q D R S one)
    Γ ⊢[PRAAx] scalarCurveAction p k D I R S d a z one (descendedAction q D R S d a W) := by
  intro p q ρ a W z
  let c := packetTableContext q p D I R S U V d packet
  have odd : Γ ⊢[PRAAx] rem p two ≐ one := (div_mod_unique (z := succ (succ (succ (succ (succ two))))) (q := succ two)
      (r := one) (K' := one) (by ipra_ring) (le_refl two)).andE₂
  have full := odd_power p k odd
  have sq := ramified_septic_square _ _ _ _ _ _ _ d packet dim sign
  have curve := (ramified_septic_coefficient _ _ _ _ _ _ _ d packet dim sign).1
  have scalars := descended_scalar_equations c ρ full sq
  exact descended_scalar_curve_action p k D I R S U V d a W prime_7 hd odd (.eqRefl _) index packet
    scalars.1 (descended_scalar_curve c ρ a full curve)
    ((ramified_unit_speed c I).trans scalars.2.1.symm)

#print axioms ramified_septic_action

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
