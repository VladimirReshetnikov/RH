import IPRADerivations.Algebra.FiniteSeries.ClearedExponentialPowers
import IPRADerivations.Algebra.FiniteSeries.ClearedWordProduct
import IPRADerivations.Algebra.FiniteSeries.WeightedProduct
import IPRADerivations.Algebra.FiniteSeries.WordOrders
import IPRADerivations.Algebra.FiniteSeries.WeightedPrefactor
import IPRADerivations.Foundations.FamilyComposition

/-! # A cleared exponential of a weighted sum and the corresponding product -/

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
open LeanProofs.IPRA.Foundations.FamilyComposition

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def expMatches (f g : PTm 2) (p k F R S X d L H x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift H) ⟶
    clearedExp (Syn.shift p) (Syn.shift k) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift X)
      (Syn.shift d) (Syn.shift L) (inst2 f (var 0) (Syn.shift x)) (quo (Syn.shift d) two) ≐
    inst2 g (var 0) (Syn.shift y))
omit [Coefficients] in
ipra_subst expMatches [subst_clearedExp,subst_inst2,quo,Syn.subst_shift,Syn.shift_subst]

theorem cleared_exp_weighted [ModularCoefficients] (f g : PTm 2) (p k F R S X d L H W x y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (rows : Γ ⊢[PRAAx] wordOrders f (pw p k) F d L (wordBlock d L * two) H x)
    (agree : Γ ⊢[PRAAx] expMatches f g p k F R S X d L H x y) :
    let q := pw p k
    let N := wordLength d L
    Γ ⊢[PRAAx] clearedExp p k F R S X d L (weightedSum f q F N H W x) (quo d two) ≐
      weightedProduct g q F R S N H W y := by
  dsimp only
  ipra_induct_upto H using [subst_clearedExp,subst_weightedSum,subst_weightedProduct,subst_wordLength,pw,quo]
  · refine (cleared_exp_congr _ _ _ _ _ _ _ _ _ (weighted_sum_zero _ _ _ _ _ _)).eqTrans ?_
    exact (cleared_exp_zero _ _ _ _ _ _ _ _ _ hp hq hF hR).eqTrans (weighted_product_zero _ _ _ _ _ _ _ _).eqSymm
  · ipra_step [ih,hi] with [hp,hq,hF,hR,rows] using [subst_prime,subst_wordOrders,subst_wordLength,
      subst_wordBlock,subst_clearedExp,subst_weightedSum,subst_weightedProduct,pw,quo]
    ipra_scope i sh Δ shifting [W]
    have pre := word_orders_prefix _ _ _ _ _ _ _ _ W' _ rows (le_of_lt hi)
    have row := word_orders_at _ _ _ _ _ _ _ _ _ rows hi
    refine (cleared_exp_congr _ _ _ _ _ _ _ _ _ (weighted_sum_succ _ _ _ _ _ _ _)).eqTrans ?_
    refine Prf.eqTrans ?_ (weighted_product_succ _ _ _ _ _ _ _ _ _).eqSymm
    refine (cleared_exp_product _ _ _ _ _ _ _ _ _ _ hp hq hF hR pre.andE₁
      (jet_support_scale _ _ _ _ _ _ _ row.andE₁) pre.andE₂
      (jet_vanish_scale _ _ _ _ _ _ row.andE₂)).eqTrans ?_
    refine jet_mul_congr _ _ _ _ _ ih ?_
    refine (cleared_exp_power _ _ _ _ _ _ _ _ _ _ hp hq hF hR row.andE₁ row.andE₂).eqTrans ?_
    exact jet_power_congr _ _ _ _ _ (agree.allOpen.wk2.impE hi) (.eqRefl _)

def expData (p k F R S X d L : PTm n) :=
  pairT (productData p k F R S X) (pairT d L)
omit [Coefficients] in
ipra_subst expData [subst_productData]

def expProgram : PTm 2 :=
  let t := fstT (var 1)
  let a := fstT (fstT t)
  let b := sndT (fstT t)
  let c := sndT t
  let d := fstT (sndT (var 1))
  clearedExp (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c)
    d (sndT (sndT (var 1))) (var 0) (quo d two)

theorem exp_program_at (p k F R S X d L A : PTm n) :
    Γ ⊢[PRAAx] inst2 expProgram A (expData p k F R S X d L) ≐
      clearedExp p k F R S X d L A (quo d two) := by
  ipra_eval [expProgram,expData,productData,subst_clearedExp,quo]

theorem exp_matches_map (f : PTm 2) (p k F R S X d L H x : PTm n) :
    Γ ⊢[PRAAx] expMatches f (mapFamily expProgram f) p k F R S X d L H x
      (pairT (expData p k F R S X d L) x) := by
  unfold expMatches
  ipra_enter [_hi] using [subst_expData]
  exact ((map_family_at _ _ _ _ _).eqTrans (exp_program_at _ _ _ _ _ _ _ _ _)).eqSymm

def factorMatches (h f g : PTm 2) (p k F R S X d L H z x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift H) ⟶
    inst2 h (var 0) (Syn.shift z) ≐
      clearedProduct (Syn.shift p) (Syn.shift k) (Syn.shift F) (Syn.shift R)
        (Syn.shift S) (Syn.shift X) (Syn.shift d) (Syn.shift L)
        (inst2 g (var 0) (Syn.shift y)) (inst2 f (var 0) (Syn.shift x)) (quo (Syn.shift d) two))
omit [Coefficients] in
ipra_subst factorMatches [subst_clearedProduct,subst_inst2,quo,Syn.subst_shift,Syn.shift_subst]

theorem cleared_weighted_factors [ModularCoefficients] (h f g : PTm 2) (p k F R S X d L H W z x y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (rows : Γ ⊢[PRAAx] wordOrders f (pw p k) F d L (wordBlock d L * two) H x)
    (factors : Γ ⊢[PRAAx] factorMatches h f g p k F R S X d L H z x y) :
    let q := pw p k
    let N := wordLength d L
    Γ ⊢[PRAAx] weightedProduct h q F R S N H W z ≐
      clearedProduct p k F R S X d L (weightedWords g d L q F R S H W y)
        (weightedSum f q F N H W x) (quo d two) := by
  intro q N
  have exps := cleared_exp_weighted f _ p k F R S X d L H W x _ hp hq hF hR rows
    (exp_matches_map _ _ _ _ _ _ _ _ _ _ _)
  refine weighted_prefactor h g _ q F R S p d L H W z y _ _ hq hF hR exps ?_
  unfold q
  ipra_enter [hi] using [subst_wordLength,subst_dilateData,subst_expData,pw]
  refine (factors.allOpen.wk.impE hi).eqTrans ?_
  exact (jet_mul_congr _ _ _ _ _ (dilate_map_at _ _ _ _ _ _ _ _)
    ((map_family_at _ _ _ _ _).eqTrans (exp_program_at _ _ _ _ _ _ _ _ _))).eqSymm

theorem cleared_residual_factor [ModularCoefficients] (h f g : PTm 2) (p k F R S X d L C H W z x y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (rows : Γ ⊢[PRAAx] wordOrders f (pw p k) F d L (wordBlock d L * two) H x)
    (factors : Γ ⊢[PRAAx] factorMatches h f g p k F R S X d L H z x y) :
    let q := pw p k
    let N := wordLength d L
    Γ ⊢[PRAAx] residualProduct h q F R S p d L C H W z ≐
      clearedProduct p k F R S X d L (totalPrefactor g q F R S d L C H W y)
        (weightedSum f q F N H W x) (quo d two) := by
  intro q N
  have eq := cleared_weighted_factors h f g p k F R S X d L H W z x y hp hq hF hR rows factors
  exact residual_product_factor h g q F R S p d L C H W z y _ hq hF hR eq

#print axioms cleared_residual_factor
#print axioms cleared_exp_weighted
#print axioms exp_program_at
#print axioms exp_matches_map
#print axioms cleared_weighted_factors

end LeanProofs.IPRA.Algebra.FiniteSeries
