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
  let q := pw p k
  have hk := le_trans hd (le_add_right d d)
  have small := WeightedMangoldt.pw_lt_exp hp.andE₁ (Common.pred_lt (Common.pos_of_one_le hk))
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) (pred k)
  unfold parameterPacket at packet
  ipra_rcases packet as ⟨_,hq,_,_,hi,dim,hR,_,_,_⟩
  have hD := le_trans Common.one_le_two dim
  have room : Γ ⊢[PRAAx] lt d k := le_congr (by ipra_ring) (.eqRefl _) (Common.add_le_add (le_refl d) hd)
  refine .impI ?_
  have hm : lt (succ I) (succ d) :: Γ ⊢[PRAAx] lt (succ I) (succ d) := .hyp0
  have prec := lt_of_le_of_lt (Common.le_of_lt_succ hm) room.wk
  refine packet_scalar_cancel p k D I (pw p (pred k)) _ _ hp.wk pos.wk small.wk hi.wk ?_
  exact scalar_coefficient_test p k D R S d I T g B hp.andE₁.wk hq.wk hD.wk hR.wk hd.wk width.wk
    low.wk tan.wk div.wk supp.wk eq.wk (fun A => monic_unit_action q D R S A hq.wk hD.wk hR.wk)
    hm prec (test.wk.impE hm)

#print axioms scalar_input_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
