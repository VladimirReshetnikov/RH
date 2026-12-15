import IPRADerivations.Algebra.FiniteSeries.ExponentialDegree
import IPRADerivations.Algebra.FiniteSeries.SupportPower
import IPRADerivations.Algebra.FiniteSeries.DegreeLayers
import IPRADerivations.Algebra.FiniteSeries.WordBalance
import IPRADerivations.Algebra.FiniteSeries.WordSupport

/-! # Clear an exponential one homogeneous degree at a time -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_exponential_support (f : PTm 2) (x p k F R S X d N A m : PTm n)
    (hz : Γ ⊢[PRAAx] inst2 f zero x ≐ zero) (closed : Γ ⊢[PRAAx] supportClosed f x N)
    (hA : Γ ⊢[PRAAx] jetSupport f x (pw p k) F N A) :
    Γ ⊢[PRAAx] jetSupport f x (pw p k) F N (jetExponential p k F R S X d N A m) := by
  refine jet_support_sum _ _ _ _ _ _ _ _ ?_
  ipra_enter [_hi] with [hz,closed,hA] using
    [subst_inst2,subst_supportClosed,subst_jetSupport,subst_jetMainData,pw]
  ipra_rw [jet_main_at] using [subst_jetSupport]
  refine jet_support_scale _ _ _ _ _ _ _ ?_
  exact jet_support_act _ _ _ _ _ _ _ _ _ (jet_support_power _ _ _ _ _ _ _ _ _ hz closed hA)

def expLayer : PTm 2 :=
  let v := sndT (var 1)
  let a := fstT (fstT v)
  let b := sndT (fstT v)
  let c := fstT (sndT v)
  let e := sndT (sndT v)
  jetExponential (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c)
    (var 0) (fstT (var 1)) (sndT e) (fstT e)

theorem exp_layer_at (p k F R S X N A m j : PTm n) :
    Γ ⊢[PRAAx] inst2 expLayer j (jetMainData p k F R S X m N A) ≐
      jetExponential p k F R S X j N A m := by
  ipra_eval [expLayer,jetMainData,mainData,subst_jetExponential]

def clearedExp (p k F R S X d L A m : PTm n) :=
  degreeLayers expLayer d L (jetMainData p k F R S X m (wordLength d L) A)
omit [Coefficients] in
ipra_subst clearedExp [subst_degreeLayers,subst_jetMainData,subst_wordLength]

theorem cleared_exp_at (p k F R S X d L A m i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (wordLength d L)) :
    let j := quo i (wordBlock d L)
    Γ ⊢[PRAAx] entry (clearedExp p k F R S X d L A m) i ≐
      entry (jetExponential p k F R S X j (wordLength d L) A m) i :=
  (degree_layer_at _ _ _ _ _ hi).eqTrans (entry_congr (exp_layer_at _ _ _ _ _ _ _ _ _ _) (.eqRefl _))

theorem cleared_exp_support (p k F R S X d L A m : PTm n)
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) A) :
    Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L)
      (clearedExp p k F R S X d L A m) := by
  refine degree_layers_support _ _ _ _ _ _ ?_
  unfold layersSupported
  ipra_enter [_hj] with [supp] using [subst_wordLength,subst_jetMainData,subst_jetSupport,pw]
  ipra_rw [exp_layer_at] using [subst_jetSupport]
  exact jet_exponential_support _ _ _ _ _ _ _ _ _ _ _ _ (word_mask_zero _ _) (word_support_closed _ _) supp

theorem cleared_exp_balance [ModularCoefficients] (p k F R S X d L A m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) A (wordBlock d L * two)) :
    Γ ⊢[PRAAx] jetExponential p k F R S X d (wordLength d L) A m ≐
      wordBalance (pw p k) F d L p (clearedExp p k F R S X d L A m) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hp,hA] using [subst_prime,subst_wordLength,subst_wordBlock,
    subst_jetVanish,subst_jetExponential,subst_wordBalance,subst_clearedExp,pw]
  refine (exponential_degree _ _ _ _ _ _ _ _ _ _ _ hp hA hi).eqTrans ?_
  refine Prf.eqTrans ?_ (word_balance_at _ _ _ _ _ _ _ hi).eqSymm
  exact scalar_right_congr _ _ _ (cleared_exp_at _ _ _ _ _ _ _ _ _ _ _ hi).eqSymm

#print axioms jet_exponential_support
#print axioms exp_layer_at
#print axioms cleared_exp_at
#print axioms cleared_exp_support
#print axioms cleared_exp_balance

end LeanProofs.IPRA.Algebra.FiniteSeries
