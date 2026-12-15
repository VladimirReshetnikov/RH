import IPRADerivations.Algebra.FiniteSeries.ExponentialLayers
import IPRADerivations.Algebra.FiniteSeries.OffsetPower
import IPRADerivations.Algebra.FiniteSeries.DegreeActions
import IPRADerivations.Algebra.FiniteSeries.ExponentialOrder
import IPRADerivations.Algebra.FiniteSeries.EntrySum

/-! # Two computations of the degree-cleared exponential

Allocate p^(j−2) to each degree-j term of the argument and p² to
its order weight. The order bound makes subtraction exact on every
contributing term. -/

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

theorem order_argument (p k F R S X d L A m : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) A)
    (hA : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) A (wordBlock d L * two)) :
    let q := pw p k
    let N := wordLength d L
    let T := fun Z => jetMainTerm p k F R S X (m+m) N Z m
    Γ ⊢[PRAAx] offsetDilation q F d L p (two*m) (T A) ≐
      T (offsetDilation q F d L p two A) := by
  have pos := le_trans Common.one_le_two hq
  refine (degree_weights_scale _ _ _ _ _ _ _ _ pos).eqTrans ?_
  refine jet_scale_congr _ _ _ (.eqRefl _) ?_
  refine (degree_weights_act _ _ _ _ _ _ _ _ _ _ pos hF).eqTrans ?_
  exact jet_act_congr _ _ _ _ _ (.eqRefl _)
    (offset_dilation_power _ _ _ _ _ _ _ _ _ _ hq hF hR supp hA)

variable [ModularCoefficients]

theorem order_argument_at (p k F R S X d L A m i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) A)
    (hA : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) A (wordBlock d L * two))
    (hi : Γ ⊢[PRAAx] lt i (wordLength d L)) :
    let q := pw p k
    let N := wordLength d L
    let j := quo i (wordBlock d L)
    let B := offsetDilation q F d L p two A
    Γ ⊢[PRAAx] entry (jetMainTerm p k F R S X j N A m) i ≐
      entry (jetMainTerm p k F R S X (m+m) N B m) i :=
  (order_weight_at _ _ _ _ _ _ _ _ _ _ _ hp hA hi).eqTrans
    (entry_congr (order_argument _ _ _ _ _ _ _ _ _ _ hq hF hR supp hA) (.eqRefl _))

theorem cleared_order_at (p k F R S X d L A m i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) A)
    (hA : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) A (wordBlock d L * two))
    (hi : Γ ⊢[PRAAx] lt i (wordLength d L)) :
    let N := wordLength d L
    let B := offsetDilation (pw p k) F d L p two A
    Γ ⊢[PRAAx] entry (clearedExp p k F R S X d L A m) i ≐ entry (orderExp p k F R S X N B m) i := by
  intro N B
  refine (cleared_exp_at _ _ _ _ _ _ _ _ _ _ _ hi).eqTrans ?_
  unfold jetExponential orderExp B N
  refine entry_sum_congr jetMainBody orderExpBody _ _ _ _ _ _ _ hi ?_
  ipra_enter [_hr] with [hp,hq,hF,hR,supp,hA,hi] using [subst_prime,subst_wordLength,
    subst_wordBlock,subst_jetSupport,subst_jetVanish,subst_jetMainData,
    subst_offsetDilation,pw,quo]
  refine (entry_congr (jet_main_at _ _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
  refine Prf.eqTrans ?_ (entry_congr (order_exp_at _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqSymm
  exact order_argument_at _ _ _ _ _ _ _ _ _ _ _ hp hq hF hR supp hA hi

theorem cleared_order (p k F R S X d L A m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) A)
    (hA : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) A (wordBlock d L * two)) :
    Γ ⊢[PRAAx] clearedExp p k F R S X d L A m ≐
      orderExp p k F R S X (wordLength d L) (offsetDilation (pw p k) F d L p two A) m := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hp,hq,hF,hR,supp,hA] using [subst_prime,subst_wordLength,
    subst_wordBlock,subst_jetSupport,subst_jetVanish,subst_clearedExp,
    subst_orderExp,subst_offsetDilation,pw]
  exact cleared_order_at _ _ _ _ _ _ _ _ _ _ _ hp hq hF hR supp hA hi

#print axioms order_argument
#print axioms order_argument_at
#print axioms cleared_order_at
#print axioms cleared_order

end LeanProofs.IPRA.Algebra.FiniteSeries
