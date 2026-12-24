import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPathScore
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGaugeMinimum

/-! # Comparing minima at different times

When time at most doubles, the previous minimizer costs at most twice
the new minimum. At the two ends one can compare directly with a seed
and with any short multiple of the matrix. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalGaugeMinimum

open_ipra
open LeanProofs.IPRA.Foundations.RangeMaximum (maxT_le le_maxT_l le_maxT_r)
open RationalColumnHeight (height height_pos)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matMul)
open RationalOrthogonalBasis (vecZero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G d M t u X Y E e γ r : PTm n}

theorem score_time_le (G d M X : PTm n) (hu : Γ ⊢[PRAAx] le u t) :
    Γ ⊢[PRAAx] le (score G d M u X) (score G d M t X) := by
  unfold score
  exact maxT_le (le_maxT_l _ _) (le_trans (mul_le_mul_right _ hu) (le_maxT_r _ _))

theorem score_time_mul (G d M X : PTm n) {b : PTm n}
    (hb : Γ ⊢[PRAAx] le one b) (ht : Γ ⊢[PRAAx] le t (b*u)) :
    Γ ⊢[PRAAx] le (score G d M t X) (b * score G d M u X) := by
  unfold score
  refine maxT_le (le_congr (one_mul _) (.eqRefl _) (Common.mul_le_mul hb (le_maxT_l _ _))) ?_
  exact le_trans (le_congr (.eqRefl _) (mul_assoc _ _ _) (mul_le_mul_right _ ht))
    (mul_le_mul_left b (le_maxT_r _ _))

/-- Only the earlier column has to minimize. -/
theorem adjacent_score (hu : Γ ⊢[PRAAx] le u t) (ht : Γ ⊢[PRAAx] le t (two*u))
    (ix : Γ ⊢[PRAAx] integerRect X d one) (live : Γ ⊢[PRAAx] neg (vecZero X d))
    (least : lower Γ (score G d M u) d (score G d M u Y)) :
    Γ ⊢[PRAAx] le (score G d M t Y) (two * score G d M t X) :=
  le_trans (score_time_mul G d M Y Common.one_le_two ht)
    (mul_le_mul_left two (le_trans (least.at_nonzero ix live) (score_time_le G d M X hu)))

theorem seed_score (he : Γ ⊢[PRAAx] le (height e d) E)
    (hg : Γ ⊢[PRAAx] le (height (matMul G e d d one) d) (M*E)) :
    Γ ⊢[PRAAx] le (score G d M one e) (M*E) :=
  maxT_le (mul_le_mul_left M he) (le_congr (one_mul _).eqSymm (.eqRefl _) hg)

theorem first_score (he : Γ ⊢[PRAAx] le (height e d) E)
    (hg : Γ ⊢[PRAAx] le (height (matMul G e d d one) d) (M*E))
    (live : Γ ⊢[PRAAx] neg (vecZero X d)) :
    Γ ⊢[PRAAx] le (score G d M one e) (E * score G d M one X) := by
  have low : Γ ⊢[PRAAx] le M (score G d M one X) :=
    le_trans (le_congr (Common.mul_one_right M) (.eqRefl _)
      (mul_le_mul_left M (height_pos live))) (le_maxT_l _ _)
  exact le_trans (seed_score he hg) (le_congr (mul_comm _ _) (.eqRefl _) (mul_le_mul_left E low))

/-- A nonzero integral seed bounds the search radius uniformly in time. -/
theorem seed_radius (hm : Γ ⊢[PRAAx] le one M) (ht : Γ ⊢[PRAAx] le t (M*M))
    (ie : Γ ⊢[PRAAx] integerRect e d one) (live : Γ ⊢[PRAAx] neg (vecZero e d))
    (he : Γ ⊢[PRAAx] le (height e d) E)
    (hg : Γ ⊢[PRAAx] le (height (matMul G e d d one) d) (M*E))
    (least : lower Γ (score G d M t) d (score G d M t X)) :
    Γ ⊢[PRAAx] le (height X d) (M*M*E) := by
  have time := le_congr (.eqRefl _) (Common.mul_one_right _).eqSymm ht
  have bound := le_trans (score_time_mul G d M e (Common.one_le_mul M M hm hm) time)
    (mul_le_mul_left _ (seed_score he hg))
  apply Common.mul_cancel_le hm
  exact le_trans (le_maxT_l _ _) (le_trans (least.at_nonzero ie live)
    (le_congr (.eqRefl _) (by ipra_ring) bound))

theorem last_height (hm : Γ ⊢[PRAAx] le one M) (hr : Γ ⊢[PRAAx] le one r)
    (ig : Γ ⊢[PRAAx] integerRect γ d one) (live : Γ ⊢[PRAAx] neg (vecZero γ d))
    (small : Γ ⊢[PRAAx] le (height γ d) M)
    (image : Γ ⊢[PRAAx] le (height (matMul G γ d d one) d) r)
    (least : lower Γ (score G d M (M*M)) d (score G d M (M*M) X)) :
    Γ ⊢[PRAAx] le (height (matMul G X d d one) d) r := by
  have bound : Γ ⊢[PRAAx] le (score G d M (M*M) γ) (M*M*r) :=
    maxT_le (le_trans (mul_le_mul_left M small)
      (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (M*M) hr)))
      (mul_le_mul_left (M*M) image)
  exact Common.mul_cancel_le (Common.one_le_mul M M hm hm)
    (le_trans (le_maxT_r _ _) (le_trans (least.at_nonzero ig live) bound))

#print axioms score_time_le
#print axioms score_time_mul
#print axioms adjacent_score
#print axioms seed_score
#print axioms first_score
#print axioms seed_radius
#print axioms last_height

end LeanProofs.IPRA.Analysis.RationalGaugeMinimum
