import IPRADerivations.Algebra.FiniteSeries.ClearedExponentialPowers
import IPRADerivations.Algebra.FiniteSeries.ClearedWordProduct
import IPRADerivations.Algebra.FiniteSeries.QuotientFactor
import IPRADerivations.Algebra.FiniteSeries.Interchange
import IPRADerivations.Algebra.FiniteSeries.WordProduct

/-! # Combine or remove a cleared exponential factor -/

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

def removeExponential (p k F R S X d L Y A : PTm n) :=
  let q := pw p k
  let N := wordLength d L
  jetMul q F R S N Y (clearedExp p k F R S X d L (jetScale q F N (pred q) A) (quo d two))
omit [Coefficients] in
ipra_subst removeExponential [subst_jetMul,subst_clearedExp,subst_jetScale,subst_wordLength,pw,quo]

variable [ModularCoefficients]

theorem exponential_removed (p k F R S X d L Y A : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) A)
    (low : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) A (wordBlock d L * two))
    (unit : Γ ⊢[PRAAx] jetMul (pw p k) F R S (wordLength d L) Y
      (jetUnit (pw p k) F R S (wordLength d L)) ≐ Y) :
    Γ ⊢[PRAAx] jetMul (pw p k) F R S (wordLength d L) (removeExponential p k F R S X d L Y A)
      (clearedExp p k F R S X d L A (quo d two)) ≐ Y :=
  jet_cancel_inverse _ _ _ _ _ _ _ _ hq hF hR unit
    (cleared_exp_inverse _ _ _ _ _ _ _ _ _ hp hq hF hR supp low)

theorem factor_of_divisibility [CoordinateCoefficients] (p k F R S X d L Y A : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) A)
    (low : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) A (wordBlock d L * two))
    (supportY : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) Y)
    (unit : Γ ⊢[PRAAx] jetMul (pw p k) F R S (wordLength d L) Y
      (jetUnit (pw p k) F R S (wordLength d L)) ≐ Y)
    (div : Γ ⊢[PRAAx] degreeDivisible p F d L (removeExponential p k F R S X d L Y A)) :
    let W := quotientWords p F d L (removeExponential p k F R S X d L Y A)
    Γ ⊢[PRAAx] Y ≐ clearedProduct p k F R S X d L W A (quo d two) := by
  exact quotient_factor _ _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hp.andE₁) hq hF hR supportY
    (cleared_exp_support _ _ _ _ _ _ _ _ _ _ (jet_support_scale _ _ _ _ _ _ _ supp))
    unit (cleared_exp_inverse _ _ _ _ _ _ _ _ _ hp hq hF hR supp low) div

theorem cleared_factors (p k F R S X d L W V A B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (suppA : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) A)
    (suppB : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) B)
    (hA : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) A (wordBlock d L * two))
    (hB : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) B (wordBlock d L * two)) :
    let q := pw p k
    let N := wordLength d L
    let factor := fun T Z => clearedProduct p k F R S X d L T Z (quo d two)
    Γ ⊢[PRAAx] factor (wordProduct d L q F R S W V) (jetAdd q F N A B) ≐
      jetMul q F R S N (factor W A) (factor V B) := by
  intro q N factor
  have pref := word_dilation_product d L q F R S p W V (le_trans Common.one_le_two hq) hF
  have exps := cleared_exp_product p k F R S X d L A B hp hq hF hR suppA suppB hA hB
  exact (jet_mul_congr q F R S N pref exps).eqTrans
    (jet_mul_interchange _ _ _ _ _ _ _ _ _ hq hF hR)

#print axioms exponential_removed
#print axioms factor_of_divisibility
#print axioms cleared_factors

end LeanProofs.IPRA.Algebra.FiniteSeries
