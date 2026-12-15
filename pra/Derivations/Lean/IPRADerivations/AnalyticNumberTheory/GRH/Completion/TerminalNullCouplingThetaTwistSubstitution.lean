import IPRADerivations.Algebra.FiniteSeries.IntegralTwist
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaUnitAction
import IPRADerivations.Algebra.FiniteSeries.EvaluationMap

/-! # Evaluate the computed witness in either coefficient algebra -/

set_option autoImplicit false
set_option maxHeartbeats 1950000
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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def witnessAt (p k F R S d L z g Y Z : PTm n) :=
  evalJet (pw p k) F R S d (wordLength d L) Z (integralTwistWitness p k F R S d z g Y)
ipra_subst witnessAt [pw,subst_evalJet,subst_wordLength,subst_integralTwistWitness]

theorem relation_of_integral_twist (p k F R S d L e z g Y Z A : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (fixed : Γ ⊢[PRAAx] jetMul (pw p k) F R S (succ d) Y (jetUnit (pw p k) F R S (succ d)) ≐ Y)
    (init : Γ ⊢[PRAAx] entry Y zero ≐ coeffUnit (pw p k) F R S)
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) Z)
    (hom : Γ ⊢[PRAAx] wordHomogeneous (pw p k) F d L one Z)
    (eq : Γ ⊢[PRAAx] evalJet (pw p k) F R S d (wordLength d L) Z Y ≐ A)
    (test : Γ ⊢[PRAAx] integralTwist p k F R S d e z g Y) :
    Γ ⊢[PRAAx] twistRelation p k F R S d L e z g (witnessAt p k F R S d L z g Y Z) A := by
  have rel := univariate_of_integral_twist _ _ _ _ _ _ _ _ _ _ hp hq hF hR fixed init test
  have step := twist_relation_of_univariate _ _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR supp hom rel
  ipra_rw [eq] at step using [subst_twistRelation]
  exact step

theorem mapped_relation_of_integral_twist (f : PTm 2) (p k F R S J r t x d L e z g Y Z A : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw (pw p k) J))
    (map : Γ ⊢[PRAAx] coeffHom f (pw p k) F R S (pw p k) J r t x)
    (fixed : Γ ⊢[PRAAx] jetMul (pw p k) F R S (succ d) Y (jetUnit (pw p k) F R S (succ d)) ≐ Y)
    (init : Γ ⊢[PRAAx] entry Y zero ≐ coeffUnit (pw p k) F R S)
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) Z)
    (hom : Γ ⊢[PRAAx] wordHomogeneous (pw p k) F d L one Z)
    (eq : Γ ⊢[PRAAx] evalJet (pw p k) F R S d (wordLength d L) Z Y ≐ A)
    (test : Γ ⊢[PRAAx] integralTwist p k J r t d e z g (jetMap f (succ d) x Y)) :
    let N := wordLength d L
    let W := witnessAt p k J r t d L z g (jetMap f (succ d) x Y) (jetMap f N x Z)
    Γ ⊢[PRAAx] twistRelation p k J r t d L e z g W (jetMap f N x A) := by
  have ev := (jet_map_eval f _ _ _ _ _ _ _ _ _ d (wordLength d L) Z Y map).eqSymm.eqTrans
    (jet_map_congr f _ _ eq)
  exact relation_of_integral_twist _ _ _ _ _ _ _ _ _ _ _ _ _ hp hq hJ hr
    (jet_map_fixed f _ _ _ _ _ _ _ _ _ _ _ map fixed)
    (jet_map_initial f _ _ _ _ _ _ _ _ _ _ _ map (Common.one_le_succ d) init)
    (jet_map_support f wordMask _ _ _ _ _ _ _ _ _ _ _ _ map supp)
    (jet_map_homogeneous f _ _ _ _ _ _ _ _ _ _ _ _ _ map hom) ev test

#print axioms relation_of_integral_twist
#print axioms mapped_relation_of_integral_twist

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
