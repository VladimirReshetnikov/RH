import IPRADerivations.Algebra.FiniteSeries.TwistIteration
import IPRADerivations.Algebra.FiniteSeries.WordFactorProduct
import IPRADerivations.Algebra.FiniteSeries.WordRoot

/-! # Recover a dilation from a single twist relation and a norm of one

A separate factor for each iterate is unnecessary. The witness is a
finite product of the accumulated corrections raised to a known power. -/

set_option autoImplicit false
set_option maxHeartbeats 1920000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.TraceInvariant (run run_zero run_succ)
open LeanProofs.IPRA.Foundations.Iteration (subst_run orbit orbit_at)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
  (recoveryExponent subst_recoveryExponent recovery_exponent prime_not_dvd_pred_power)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def twistProduct (q F R S d L z s W m : PTm n) :=
  let N := wordLength d L
  let J := jetUnit q F R S N
  let y := pairT J (pairT (tripleData q F R S d L z s) W)
  jetMul q F R S N J (jetProduct (orbit twistStep) q F R S N m y)
omit [Coefficients] in
ipra_subst twistProduct [subst_wordLength,subst_jetUnit,subst_tripleData,subst_jetMul,subst_jetProduct]

theorem twist_power_product (q F R S d L z s p A W m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hA : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) A)
    (hW : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) W)
    (fixed : Γ ⊢[PRAAx] jetMul q F R S (wordLength d L) A (jetUnit q F R S (wordLength d L)) ≐ A)
    (step : Γ ⊢[PRAAx] A ≐ jetMul q F R S (wordLength d L)
      (wordTwist q F R S d L z s A) (wordDilation q F d L p W))
    (norm : Γ ⊢[PRAAx] twistNorm q F R S d L z s A m ≐ jetUnit q F R S (wordLength d L)) :
    let N := wordLength d L
    let B := twistProduct q F R S d L z s W m
    Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F N B ⋏
      (jetPower q F R S N A m ≐ wordDilation q F d L p B) := by
  refine word_factor_unit_product (orbit twistBody) (orbit twistStep) q F R S d L p m A
    (pairT A (tripleData q F R S d L z s))
    (pairT (jetUnit q F R S (wordLength d L)) (pairT (tripleData q F R S d L z s) W))
    hq hF hR ?_ norm
  ipra_enter [_hi] with [hq,hF,hR,hA,hW,fixed,step] using [subst_jetSupport,subst_wordLength,
    subst_jetMul,subst_jetUnit,subst_wordTwist,subst_wordDilation,subst_tripleData,pw]
  ipra_scope i sh Δ shifting [q,F,R,S,d,L,z,s,p,A,W]
  have row := (twist_iterate q' F' R' S' d' L' z' s' p' A' W' i hq hF hR hA hW fixed step).andE₂
  refine .andI ?_ (row.andE₂.eqTrans ?_)
  · ipra_rw [orbit_at] using [subst_jetSupport]
    exact row.andE₁
  exact jet_mul_congr _ _ _ _ _ (orbit_at _ _ _ _).eqSymm
    (word_dilation_congr _ _ _ _ _ (orbit_at _ _ _ _).eqSymm)

variable [ModularCoefficients]

theorem word_twist_root (p k F R S d L z s A W m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hm : Γ ⊢[PRAAx] neg (dvd p m))
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) A)
    (fixed : Γ ⊢[PRAAx] jetMul (pw p k) F R S (wordLength d L) A (jetUnit (pw p k) F R S (wordLength d L)) ≐ A)
    (init : Γ ⊢[PRAAx] entry A zero ≐ coeffUnit (pw p k) F R S)
    (hW : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) W)
    (step : Γ ⊢[PRAAx] A ≐ jetMul (pw p k) F R S (wordLength d L)
      (wordTwist (pw p k) F R S d L z s A) (wordDilation (pw p k) F d L p W))
    (norm : Γ ⊢[PRAAx] twistNorm (pw p k) F R S d L z s A m ≐ jetUnit (pw p k) F R S (wordLength d L)) :
    let q := pw p k
    let B := twistProduct q F R S d L z s W m
    let r := recoveryExponent p k (succ d) m
    Γ ⊢[PRAAx] A ≐ wordDilation q F d L p (jetPower q F R S (wordLength d L) B r) := by
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have facts := twist_power_product (pw p k) F R S d L z s p A W m hq hF hR supp hW fixed step norm
  exact word_dilation_root _ _ _ _ _ _ _ _ _ _ _ hp hk hF hR (Common.one_le_succ d)
    (Foundations.DyadicGain.amplitude_absorb (succ d)) hm supp fixed init facts.andE₁ facts.andE₂

#print axioms twist_power_product
#print axioms word_twist_root

end LeanProofs.IPRA.Algebra.FiniteSeries
