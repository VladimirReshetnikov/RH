import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedSymmetry
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedCurve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaKernelScalar

/-! # The prime-field symmetry in the ramified case

Compute the outer polynomial of the lifted generator by integer
multiplication. Only its order and the separate ramified
endomorphism with its residue test remain as local action data. -/

set_option autoImplicit false
set_option maxHeartbeats 1860000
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
open ModularArithmetic (primePowerInverse prime_power_inverse)
open TerminalJetExponential (inertDegree inert_square)
open DividedPowers.OrdinaryRing (scalarAction)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem ramified_scalar_equation (p d S a b f w : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (hb : Γ ⊢[PRAAx] neg (rem b p ≐ zero))
    (width : Γ ⊢[PRAAx] le two (monus p one))
    (hw : Γ ⊢[PRAAx] neg (dvd p w))
    (data :
      let q := pw p (d+d)
      let j := primePowerInverse p (d+d) b
      let I := monus p one
      let D := I+I
      let u := pred q * (j*j)
      let R := weightedRoot q p u
      let L := actionScalar q D R S
      let P := ramifiedAction q D I R S (L b)
      let Z := primeLift p (d+d) D R S w
      Γ ⊢[PRAAx] primitiveResidue p (d+d) D R S Z (pred (pw p one)) ⋏
        scalarCurveAction p (d+d) D I R S d a P b f) :
    let q := pw p (d+d)
    let j := primePowerInverse p (d+d) b
    let I := monus p one
    let D := I+I
    let u := pred q * (j*j)
    let R := weightedRoot q p u
    let L := actionScalar q D R S
    let P := ramifiedAction q D I R S (L b)
    let V := scalarVector q D (pred q) (monicMul q D R S (L b) (L b))
    Γ ⊢[PRAAx] parameterPacket q p D I R S (L u) V ⋏
      monicMul q D R S P P ≐ scalarVector q D (pred q) (L p) ⋏ curveDilation p d D I R S V a := by
  intro q j I D u R L P V
  have hk := le_trans hd (le_add_right d d)
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have hD := le_trans Common.one_le_two (le_trans width (le_add_right I I))
  have hR := weighted_root_lt q p D u (le_trans Common.one_le_two hq) hD
  exact ramified_symmetry_equation p d S a b f w _ hp hd hb width hw
    (.andI data.andE₁ (.andI (translated_prime_lift p (d+d) D R S d a w hp hq hD hR hd hw) data.andE₂))

#print axioms ramified_scalar_equation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
