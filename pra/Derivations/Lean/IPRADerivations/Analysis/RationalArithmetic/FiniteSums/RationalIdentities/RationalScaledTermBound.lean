import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalClearedAverage

/-! # Summing natural upper bounds on scaled rational terms

The scale and the summation range may both be zero. No common
denominator or sign condition on the rational terms is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.Analysis.RationalClearedSums

open_ipra
open RationalFiniteSum (sum sum_monotone termwiseLE subst_term)
open RationalSumLinearity (scaled_term sum_homogeneous)
open RationalSumConstants (sum_nat_codes)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalLE)
open RationalArithmetic (multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scaled_sum_le {F W : PTm 2} {N x y r : PTm n}
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      rationalLE (multiply (natCode (Syn.shift r)) (inst2 F (var 0) (Syn.shift x)))
        (natCode (inst2 W (var 0) (Syn.shift y))))) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode r) (sum F N x)) (natCode (ap2 (sumF W) N y)) := by
  refine rationalLE_congr (sum_homogeneous F N (natCode r) x) (sum_nat_codes W N y) ?_
  apply sum_monotone
  unfold termwiseLE
  ipra_enter [hi] using [subst_term,subst_rationalLE,subst_pairT,subst_natCode]
  refine rationalLE_congr (scaled_term _ _ _ _).eqSymm (.eqRefl _) ?_
  simpa only [Syn.shift,RationalFiniteSum.term,inst2,subst_natCode] using h.allOpen.wk.impE hi

#print axioms scaled_sum_le

end LeanProofs.IPRA.Analysis.RationalClearedSums
