import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaIsogenyProjection
import IPRADerivations.Algebra.FiniteSeries.LinearTail

/-! # The parameter equation in the residue algebra

The endomorphism supplies the nonlinear tail. Reduction gives
Y = z + Y^m with unit tangent, including when m exceeds the cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 2450000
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

theorem isogeny_residue (p d D I R S U V P K A E m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D I R S U V)
    (factor : Γ ⊢[PRAAx] isogenyFactor (pw p (d+d)) p D I R S P K)
    (eq : Γ ⊢[PRAAx] isogenyEquation (pw p (d+d)) p D R S d P A E)
    (hm : Γ ⊢[PRAAx] le two m)
    (red : Γ ⊢[PRAAx] projectJet p I (succ d) E ≐
      jetMonomial p I (succ d) m (unit (monicPacket p I zero zero))) :
    let q := pw p (d+d)
    let Y := dividedParameter q p D d A
    let B := projectJet p I (succ d) Y
    Γ ⊢[PRAAx] jetVanish q D (succ d) Y one ⋏
      B ≐ jetAdd p I (succ d) (indeterminateJet p I zero zero (succ d))
        (jetPower p I zero zero (succ d) B m) := by
  intro q Y B
  have dil := isogeny_dilation _ _ _ _ _ _ _ _ _ _ _ _ hp packet factor eq
  have norm := divided_parameter_normal q p D d A (le_trans Common.one_le_two packet.andE₂.andE₁)
  have low := divided_vanish q p D d A Y eq.andE₂.andE₁ norm dil
  have hom := packet_hom _ _ _ _ _ _ _ _ packet
  have start := jet_map_vanish _ _ _ _ _ _ _ _ _ _ _ _ _ hom low
  have lin := divided_linear _ _ _ _ _ _ _ _ _ _ _ _ hp hd packet eq dil
  have off := jet_vanish_power p I zero zero (succ d) B one m start
  ipra_rw [one_mul] at off using [subst_jetVanish]
  have power := project_parameter_power q p D I R S U V d Y E m packet low red
  refine .andI low ((project_zero_add p I (succ d) Y (le_trans Common.one_le_two hp.andE₁)).eqSymm.eqTrans ?_)
  refine jet_linear_tail _ _ _ _ _ _ _ start lin (jet_vanish_weaken _ _ _ _ _ _ off hm) ?_
  unfold B Y q at *
  ipra_enter [hj,high] with [hp,packet,factor,eq,dil,power] using [subst_prime,subst_parameterPacket,subst_isogenyFactor,subst_isogenyEquation,pw,
    subst_jetPower,subst_projectJet,subst_entry,subst_evalJet,subst_jetDilation,subst_dividedParameter]
  exact (isogeny_project_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp packet factor eq dil (.eqRefl _) hj high).eqTrans
    (entry_congr power (.eqRefl _))

#print axioms isogeny_residue

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
