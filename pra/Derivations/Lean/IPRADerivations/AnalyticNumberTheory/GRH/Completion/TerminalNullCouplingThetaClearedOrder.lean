import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaOrderArgument
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedExp
import IPRADerivations.Algebra.FiniteSeries.EntrySum

/-! Two computations of the degree-cleared exponential

Distributing the clearing over degrees gives the same table as
clearing twice each order on the argument with a quadratic offset. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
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

theorem cleared_order_at (p k F R S X d L A m i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) A)
    (hA : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) A (FiniteSeries.wordBlock d L * two))
    (hi : Γ ⊢[PRAAx] lt i (wordLength d L)) :
    let N := wordLength d L
    let B := offsetDilation (pw p k) F d L p two A
    Γ ⊢[PRAAx] entry (clearedExp p k F R S X d L A m) i ≐ entry (orderExp p k F R S X N B m) i := by
  intro N B
  refine (cleared_exp_at _ _ _ _ _ _ _ _ _ _ _ hi).eqTrans ?_
  unfold jetExponential orderExp B N
  refine entry_sum_congr jetMainBody orderExpBody _ _ _ _ _ _ _ hi ?_
  ipra_enter [_hr] with [hp,hq,hF,hR,supp,hA,hi] using [subst_prime,subst_wordLength,
    FiniteSeries.subst_wordBlock,subst_jetSupport,subst_jetVanish,subst_jetMainData,
    subst_offsetDilation,pw,quo]
  refine (entry_congr (jet_main_at _ _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
  refine Prf.eqTrans ?_ (entry_congr (order_exp_at _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqSymm
  exact order_argument_at _ _ _ _ _ _ _ _ _ _ _ hp hq hF hR supp hA hi

theorem cleared_order (p k F R S X d L A m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) A)
    (hA : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) A (FiniteSeries.wordBlock d L * two)) :
    Γ ⊢[PRAAx] clearedExp p k F R S X d L A m ≐
      orderExp p k F R S X (wordLength d L) (offsetDilation (pw p k) F d L p two A) m := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hp,hq,hF,hR,supp,hA] using [subst_prime,subst_wordLength,
    FiniteSeries.subst_wordBlock,subst_jetSupport,subst_jetVanish,subst_clearedExp,
    subst_orderExp,subst_offsetDilation,pw]
  exact cleared_order_at _ _ _ _ _ _ _ _ _ _ _ hp hq hF hR supp hA hi

#print axioms cleared_order_at
#print axioms cleared_order

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
