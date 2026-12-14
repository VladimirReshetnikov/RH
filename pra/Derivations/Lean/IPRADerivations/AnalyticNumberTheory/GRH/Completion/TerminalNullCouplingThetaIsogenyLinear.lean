import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaIsogenyDivision
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaIsogenyEquation
import IPRADerivations.Algebra.FiniteSeries.MonomialOrder

/-! # Recovering the tangent after division

The constant term is exactly zero. At the first degree the equality
after multiplication by p fixes the projection of the tangent. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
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

theorem divided_vanish (q p D d A Y : PTm n)
    (low : Γ ⊢[PRAAx] jetVanish q D (succ d) A one)
    (norm : Γ ⊢[PRAAx] jetScale q D (succ d) one Y ≐ Y)
    (dil : Γ ⊢[PRAAx] A ≐ jetDilation q D (succ d) p Y) :
    Γ ⊢[PRAAx] jetVanish q D (succ d) Y one := by
  unfold jetVanish
  ipra_enter [hi,early] with [low,norm,dil] using [subst_jetVanish,subst_jetScale,subst_jetDilation]
  ipra_scope i sh Δ
  have z := le_antisymm (Common.le_of_lt_succ early) (zero_le i)
  have row := (entry_congr dil (.eqRefl i)).eqTrans (jet_dilation_at _ _ _ _ _ _ hi)
  refine (entry_congr norm.eqSymm (.eqRefl i)).eqTrans ((jet_scale_at _ _ _ _ _ _ hi).eqTrans ?_)
  refine Prf.eqTrans ?_ (row.eqSymm.eqTrans (jet_vanish_at _ _ _ _ _ _ low hi early))
  ipra_rw [z,pw_zero] using [subst_coeffScale,subst_entry,pw]

theorem divided_linear (p d D I R S U V P A E Y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D I R S U V)
    (eq : Γ ⊢[PRAAx] isogenyEquation (pw p (d+d)) p D R S d P A E)
    (dil : Γ ⊢[PRAAx] A ≐ jetDilation (pw p (d+d)) D (succ d) p Y) :
    Γ ⊢[PRAAx] entry (projectJet p I (succ d) Y) one ≐ unit (monicPacket p I zero zero) := by
  have hi := Common.lt_succ_of_le hd
  have read := (entry_congr dil (.eqRefl one)).eqTrans (jet_dilation_at _ _ _ _ _ _ hi)
  ipra_rw [Common.pw_one] at read using [subst_coeffScale]
  have hsmall : Γ ⊢[PRAAx] lt p (pw p (d+d)) :=
    lt_congr (Common.pw_one p) (.eqRefl _) (WeightedMangoldt.pw_lt_exp hp.andE₁
      (le_congr (by ipra_ring) (.eqRefl _) (Common.add_le_add hd hd)))
  have bound := packet.andE₂.andE₂.andE₂.andE₂
  have tangent := packet_scalar_cancel p (d+d) D I p _ _ hp (le_trans Common.one_le_two hp.andE₁)
    hsmall bound.andE₁ (read.eqSymm.eqTrans eq.andE₂.andE₂.andE₁)
  refine (project_jet_at _ _ _ _ _ hi).eqTrans (tangent.eqTrans ?_)
  exact project_unit _ _ _ _ _ _ _ hp.andE₁ packet.andE₂.andE₁
    packet.andE₂.andE₂.andE₂.andE₁ bound.andE₁ bound.andE₂.andE₂.andE₁

#print axioms divided_vanish
#print axioms divided_linear

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
