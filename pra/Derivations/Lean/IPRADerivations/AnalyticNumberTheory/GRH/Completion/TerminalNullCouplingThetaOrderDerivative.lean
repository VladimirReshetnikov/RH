import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetTotal
import IPRADerivations.Algebra.FiniteSeries.EulerActions
import IPRADerivations.Algebra.FiniteSeries.EulerPower
import IPRADerivations.Combinatorics.BinomialOne
import IPRADerivations.Algebra.FiniteSeries.ExponentialProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFrobenius

/-! # Euler derivative of an exponential summand

The factor i+1 from the power rule is the first binomial coefficient
of order i+1. The same product formula that gives the exponential
addition law splits off a term of order one. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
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
open LeanProofs.IPRA.Combinatorics.BinomialIdentities (binom_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def orderDerivative (p k F R S X d L A : PTm n) :=
  jetPiece p k F R S X (one+one) (wordLength d L) one (wordEuler (pw p k) F d L A)
ipra_subst orderDerivative [subst_jetPiece,subst_wordLength,subst_wordEuler,pw]

theorem euler_jet_piece (p k F R S X d L i A : PTm n)
    (hq : Γ ⊢[PRAAx] le one (pw p k)) (hF : Γ ⊢[PRAAx] le one F) :
    let D := wordEuler (pw p k) F d L
    let J := jetPiece p k F R S X (i+i) (wordLength d L) i
    Γ ⊢[PRAAx] D (J A) ≐ J (D A) :=
  (word_euler_scale _ _ _ _ _ _ hq).eqTrans
    (jet_scale_congr _ _ _ (.eqRefl _) (word_euler_act _ _ _ _ _ _ _ _ hq hF))

theorem euler_main_step (p k F R S X d L A i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) A) :
    let q := pw p k
    let N := wordLength d L
    Γ ⊢[PRAAx] wordEuler q F d L (jetMainTerm p k F R S X (succ i + succ i) N A (succ i)) ≐
      jetMul q F R S N (jetMainTerm p k F R S X (i+i) N A i) (orderDerivative p k F R S X d L A) := by
  have pos := le_trans Common.one_le_two hq
  have b := binom_one (succ i) (Γ := Γ) (Common.one_le_succ _)
  have e := (succ_eq_add_one (Γ := Γ) i).eqTrans (add_comm _ _)
  refine (euler_jet_piece _ _ _ _ _ _ _ _ _ _ pos hF).eqTrans ?_
  refine Prf.eqTrans ?_ (jet_mul_comm _ _ _ _ _ _ _ pos hF)
  refine Prf.eqTrans ?_ (jet_piece_product p k F R S X _ _ _ (succ i) one i hp hq hF hR e)
  refine jet_piece_congr _ _ _ _ _ _ _ _ (.eqRefl _) ?_
  exact (word_euler_power_succ _ _ _ _ _ _ _ _ hq hF hR supp).eqTrans
    (jet_scale_congr _ _ _ b.eqSymm (jet_mul_comm _ _ _ _ _ _ _ pos hF))

#print axioms euler_jet_piece
#print axioms euler_main_step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
