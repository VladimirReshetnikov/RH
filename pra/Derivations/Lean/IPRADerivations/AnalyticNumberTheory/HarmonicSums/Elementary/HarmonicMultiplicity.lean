import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.RationalNonnegativePowers
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalScaledTermBound
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicUpper
import IPRADerivations.Foundations.HistogramMultiplicity

/-! # A dyadic harmonic estimate for an unsorted list

Suppose every label t below 2^k occurs at most d times. A family with
terms bounded above by 1/(t+1) has sum at most d(k+1). Multiplication
by (2^k)! lets us use the integer harmonic estimate without rounding. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.AnalyticNumberTheory.HarmonicUpper

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.FamilyComposition (mapFamily map_family_at)
open LeanProofs.IPRA.Foundations.NaturalHistogram (count sum_le_of_count_le)
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalSyntheticBounds (natCode natCode_congr natCode_multiply natCode_order natCode_nonnegative)
open Harmonic (hB inst2_h)
open Products (fact)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalArithmetic (multiply multiply_monotone)
open RationalClearedSums (scaled_sum_le)
open RationalEnergyComparison (cancel_scale)
open RationalFiniteSum (sum)
open RationalNonnegativePowers (nat_mul_fraction)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem charge {t X a : PTm n} (ht : Γ ⊢[PRAAx] lt t X)
    (ha : Γ ⊢[PRAAx] rationalLE a (fraction one (succ t))) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode (fact X)) a)
      (natCode (inst2 hB t (fact X))) := by
  rw [inst2_h]
  refine transitive (multiply_monotone _ _ _ (natCode_nonnegative (fact X)) ha) ?_
  have pos := Common.one_le_succ (Γ := Γ) t
  refine rationalLE_congr (nat_mul_fraction pos (Common.mul_one_right (fact X))).eqSymm (.eqRefl _)
    (GaussianEuclideanDistanceName.fraction_order _ _ _ one pos (le_refl _) ?_)
  exact le_congr ((one_mul _).eqTrans (Primes.fact_quo ht)).eqSymm (mul_comm _ _) (le_refl _)

private theorem scale_sum (F g : PTm 2) (J y z X : PTm n)
    (fit : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift J) ⟶
      lt (inst2 g (var 0) (Syn.shift z)) (Syn.shift X)))
    (upper : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift J) ⟶
      rationalLE (inst2 F (var 0) (Syn.shift y))
        (fraction one (succ (inst2 g (var 0) (Syn.shift z)))))) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode (fact X)) (sum F J y))
      (natCode (ap2 (sumF (mapFamily hB g)) J (pairT (fact X) z))) := by
  apply scaled_sum_le
  ipra_enter [hi] using [subst_pairT,fact,subst_ap2,PTm.subst_zero]
  exact rationalLE_congr (.eqRefl _) (natCode_congr (map_family_at _ _ _ _ _).eqSymm)
    (charge (fit.allOpen.wk.impE hi) (upper.allOpen.wk.impE hi))

theorem sum_le_of_multiplicity (F g : PTm 2) (J y z k d : PTm n)
    (fit : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift J) ⟶
      lt (inst2 g (var 0) (Syn.shift z)) (Syn.shift (pw two k))))
    (cap : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (pw two k)) ⟶
      le (count g (Syn.shift J) (Syn.shift z) (var 0)) (Syn.shift d)))
    (upper : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift J) ⟶
      rationalLE (inst2 F (var 0) (Syn.shift y))
        (fraction one (succ (inst2 g (var 0) (Syn.shift z)))))) :
    Γ ⊢[PRAAx] rationalLE (sum F J y) (natCode (d*succ k)) := by
  let X := pw two k
  have h := sum_le_of_count_le hB g X J (fact X) z d fit cap
  have bound := le_trans h (mul_le_mul_left d (harmonic_upper k (fact X)))
  apply cancel_scale (Primes.factorial_positive X)
  refine transitive (scale_sum F g J y z X fit upper) ?_
  exact rationalLE_congr (.eqRefl _) (natCode_multiply _ _).eqSymm
    (natCode_order _ _ (le_congr (.eqRefl _) (by ipra_ring) bound))

#print axioms sum_le_of_multiplicity

end LeanProofs.IPRA.AnalyticNumberTheory.HarmonicUpper
