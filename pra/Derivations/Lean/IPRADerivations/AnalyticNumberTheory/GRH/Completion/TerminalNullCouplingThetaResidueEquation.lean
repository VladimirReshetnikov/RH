import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaResidueAction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveAction

/-! # Dilation and reduction from a single projected coefficient

Choose the actual coefficient at degree I+1 in the sparse equation
for T. Use the signed association in the source algebra for rescaling,
and only compare this coefficient with the chosen lift in the quotient. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthResidueSums (scalarVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem signed_isogeny_equation (q p D I R S U V P J B d T g : PTm n)
    (hd : Γ ⊢[PRAAx] le one d)
    (signed : Γ ⊢[PRAAx] signedAction q p D I R S U V P J B)
    (start : Γ ⊢[PRAAx] jetVanish q D (succ d) T one)
    (tan : Γ ⊢[PRAAx] entry T one ≐ scalarVector q D p (unit (monicPacket q D R S)))
    (div : Γ ⊢[PRAAx] jetDivisible q D p (succ d) T)
    (supp : Γ ⊢[PRAAx] congruenceSupport q D (succ d) I one T)
    (eq : Γ ⊢[PRAAx] jetRescale q D R S (succ d) P T ≐ evalJet q D R S d (succ d) T g) :
    let N := succ d
    let A := shiftRescale q D R S N (MonicBasis.basis q D one) T
    let E := scaledEndomorphism q D R S N J (succ I) (entry g (succ I)) (congruenceTail q D N I g)
    Γ ⊢[PRAAx] isogenyEquation q p D R S d P A E := by
  unfold signedAction at signed
  ipra_rcases signed as ⟨packet,width,fixed,_,_,root⟩
  unfold parameterPacket at packet
  ipra_rcases packet as ⟨_,hq,_,_,_,dim,hR,_,_,_⟩
  exact signed_isogeny_equation_at q p D I R S d (MonicBasis.basis q D one) P J T g
    hd hq (le_trans Common.one_le_two dim) hR width fixed root start tan div supp eq

theorem residue_equation (p d D I R S U V P J B T g : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (signed : Γ ⊢[PRAAx] signedAction (pw p (d+d)) p D I R S U V P J B)
    (start : Γ ⊢[PRAAx] jetVanish (pw p (d+d)) D (succ d) T one)
    (tan : Γ ⊢[PRAAx] entry T one ≐ scalarVector (pw p (d+d)) D p (unit (monicPacket (pw p (d+d)) D R S)))
    (div : Γ ⊢[PRAAx] jetDivisible (pw p (d+d)) D p (succ d) T)
    (supp : Γ ⊢[PRAAx] congruenceSupport (pw p (d+d)) D (succ d) I one T)
    (eq : let q := pw p (d+d)
      Γ ⊢[PRAAx] jetRescale q D R S (succ d) P T ≐ evalJet q D R S d (succ d) T g)
    (row : Γ ⊢[PRAAx] lt (succ I) (succ d) ⟶
      scalarVector p I one (entry g (succ I)) ≐ scalarVector p I one B) :
    let q := pw p (d+d)
    let A := shiftRescale q D R S (succ d) (MonicBasis.basis q D one) T
    let Y := dividedParameter q p D d A
    Γ ⊢[PRAAx] A ≐ jetDilation q D (succ d) p Y ⋏
      parameterEquation q D I R S d Y (isogenyError q p D I R S V d Y (succ I)) (succ I) := by
  have packet := signed.andE₁
  have hm := Common.succ_le_succ (le_trans Common.one_le_two signed.andE₂.andE₁)
  have factor := signed_action_factor _ _ _ _ _ _ _ _ _ _ _ signed
  have act := signed_isogeny_equation _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd signed start tan div supp eq
  have projected := project_scaled_endomorphism _ _ _ _ _ _ _ _ _ _ _ _ _ _ signed
    (congruence_tail_vanish _ _ _ _ g) row
  exact .andI (isogeny_dilation _ _ _ _ _ _ _ _ _ _ _ _ hp packet factor act)
    (isogeny_parameter _ _ _ _ _ _ _ _ _ _ _ _ _ hp hd packet factor act hm projected)

#print axioms signed_isogeny_equation
#print axioms residue_equation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
