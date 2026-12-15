import IPRADerivations.Algebra.FiniteSeries.ScalarInputProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaParameterCancellation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaKernelScalar
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaResidueEquation
import IPRADerivations.Algebra.FiniteSeries.ScalarCoefficient

/-! # Read the projected coefficient of multiplication by p from T

At the working precision k = 2d, the first nonlinear row m of T
satisfies m < k whenever m is stored. Cancellation is needed only
after projecting to the residue ring. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthResidueScalar (scalar_vector_multiply)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open HeckeColengthResidueAdd (sumVector subst_sumVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scalar_input_row (p d D I R S U V T g B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D I R S U V)
    (width : Γ ⊢[PRAAx] le two I)
    (low : Γ ⊢[PRAAx] jetVanish (pw p (d+d)) D (succ d) T one)
    (tan : Γ ⊢[PRAAx] entry T one ≐ coeffScalar (pw p (d+d)) D R S p)
    (div : Γ ⊢[PRAAx] jetDivisible (pw p (d+d)) D p (succ d) T)
    (supp : Γ ⊢[PRAAx] congruenceSupport (pw p (d+d)) D (succ d) I one T)
    (eq : let q := pw p (d+d)
      Γ ⊢[PRAAx] jetRescale q D R S (succ d) (coeffScalar q D R S p) T ≐ evalJet q D R S d (succ d) T g)
    (test : Γ ⊢[PRAAx] lt (succ I) (succ d) ⟶ scalarInputTest p (d+d) D (succ I) T B) :
    Γ ⊢[PRAAx] lt (succ I) (succ d) ⟶ scalarVector p I one (entry g (succ I)) ≐ scalarVector p I one B := by
  let k := d+d
  unfold parameterPacket at packet
  ipra_rcases packet as ⟨_,hq,_,_,hi,_,hR,_,_,_⟩
  have room : Γ ⊢[PRAAx] lt d k := le_congr (by ipra_ring) (.eqRefl _) (Common.add_le_add (le_refl d) hd)
  exact projection_of_scalar_input p k d D I R S T g B hp hd room hq hi hR width low tan div supp eq test

#print axioms scalar_input_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
