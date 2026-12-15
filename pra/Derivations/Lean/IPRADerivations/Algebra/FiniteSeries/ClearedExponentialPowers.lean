import IPRADerivations.Algebra.FiniteSeries.ClearedExponentialLaws
import IPRADerivations.Algebra.FiniteSeries.ModularScale

/-! # Powers and inverses of a cleared exponential -/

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

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem cleared_exp_power (p k F R S X d L A t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) A)
    (hA : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) A (wordBlock d L * two)) :
    let q := pw p k
    let N := wordLength d L
    let exp := fun Z => clearedExp p k F R S X d L Z (quo d two)
    Γ ⊢[PRAAx] exp (jetScale q F N t A) ≐ jetPower q F R S N (exp A) t := by
  dsimp only
  ipra_induct t using [subst_clearedExp,subst_jetScale,subst_jetPower,subst_wordLength,pw,quo]
  · refine (cleared_exp_congr _ _ _ _ _ _ _ _ _ (jet_scale_zero _ _ _ _ (le_trans Common.one_le_two hq))).eqTrans ?_
    exact (cleared_exp_zero _ _ _ _ _ _ _ _ _ hp hq hF hR).eqTrans (jet_power_zero _ _ _ _ _ _).eqSymm
  · ipra_step [ih] with [hp,hq,hF,hR,supp,hA] using [subst_prime,subst_jetSupport,subst_jetVanish,
      subst_wordBlock,subst_wordLength,subst_clearedExp,subst_jetScale,subst_jetPower,pw,quo]
    refine (cleared_exp_congr _ _ _ _ _ _ _ _ _ (jet_scale_succ _ _ _ _ _ (le_trans Common.one_le_two hq))).eqTrans ?_
    refine Prf.eqTrans ?_ (jet_power_succ _ _ _ _ _ _ _).eqSymm
    refine Prf.eqTrans ?_ (jet_mul_congr _ _ _ _ _ ih (cleared_exp_scale_one _ _ _ _ _ _ _ _ _ _ hq hF hR))
    exact cleared_exp_product _ _ _ _ _ _ _ _ _ _ hp hq hF hR
      (jet_support_scale _ _ _ _ _ _ _ supp) (jet_support_scale _ _ _ _ _ _ _ supp)
      (jet_vanish_scale _ _ _ _ _ _ hA) (jet_vanish_scale _ _ _ _ _ _ hA)

theorem cleared_exp_inverse (p k F R S X d L A : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) A)
    (hA : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) A (wordBlock d L * two)) :
    let q := pw p k
    let N := wordLength d L
    let E := fun Z => clearedExp p k F R S X d L Z (quo d two)
    Γ ⊢[PRAAx] jetMul q F R S N (E (jetScale q F N (pred q) A)) (E A) ≐ jetUnit q F R S N := by
  intro q N E
  have pos := le_trans Common.one_le_two hq
  have power := fun t => cleared_exp_power p k F R S X d L A t hp hq hF hR supp hA
  refine (jet_mul_congr _ _ _ _ _ (power (pred q)) (.eqRefl _)).eqTrans ?_
  refine (jet_power_succ _ _ _ _ _ _ _).eqSymm.eqTrans ?_
  refine (jet_power_congr _ _ _ _ _ (.eqRefl _) (Common.pos_of_one_le pos).eqSymm).eqTrans ?_
  refine (power q).eqSymm.eqTrans ?_
  refine (cleared_exp_congr _ _ _ _ _ _ _ _ _ (jet_scale_modulus _ _ _ _ pos)).eqTrans ?_
  exact cleared_exp_zero _ _ _ _ _ _ _ _ _ hp hq hF hR

theorem cleared_exp_unit (p k F R S X d L A : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) A)
    (hA : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) A (wordBlock d L * two)) :
    let q := pw p k
    let N := wordLength d L
    let E := fun Z => clearedExp p k F R S X d L Z (quo d two)
    Γ ⊢[PRAAx] jetMul q F R S N (E A) (jetUnit q F R S N) ≐ E A := by
  intro q N E
  refine (jet_mul_comm _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF).eqTrans ?_
  refine (jet_mul_congr _ _ _ _ _ (jet_power_zero q F R S N (E A)).eqSymm (.eqRefl _)).eqTrans ?_
  refine (jet_power_succ _ _ _ _ _ _ _).eqSymm.eqTrans ?_
  refine (cleared_exp_power _ _ _ _ _ _ _ _ _ one hp hq hF hR supp hA).eqSymm.eqTrans ?_
  exact cleared_exp_scale_one _ _ _ _ _ _ _ _ _ _ hq hF hR

#print axioms cleared_exp_power
#print axioms cleared_exp_inverse
#print axioms cleared_exp_unit

end LeanProofs.IPRA.Algebra.FiniteSeries
