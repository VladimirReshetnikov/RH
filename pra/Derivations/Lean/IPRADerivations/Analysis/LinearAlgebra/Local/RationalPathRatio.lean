import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPathColumn

/-! # One score comparison for every consecutive pair

At the first step use the seed height. Later times at most
double, so a common factor of twice the seed height suffices
against every nonzero integral competitor. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalGaugeMinimum

open_ipra
open RationalColumnHeight (height height_pos)
open RationalIntegralBlocks (integerRect)
open RationalOrthogonalBasis (vecZero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G d e i : PTm n} {E D a X : PTm n}

theorem column_ratio (i : PTm n) (ig : Γ ⊢[PRAAx] integerRect G d d)
    (ie : Γ ⊢[PRAAx] integerRect e d one) (live : Γ ⊢[PRAAx] neg (vecZero e d))
    (ix : Γ ⊢[PRAAx] integerRect X d one) (nx : Γ ⊢[PRAAx] neg (vecZero X d)) :
    let s := score G d (span G d e) (succ i)
    Γ ⊢[PRAAx] le (s (column G d e i)) (two * height e d * s X) := by
  dsimp only
  ipra_cases lt_or_le zero i as [pos,lo] with [ig,ie,live,ix,nx]
  · have ht : _ ⊢[PRAAx] le (succ i) (two*i) :=
      le_congr (succ_eq_add_one i).eqSymm (by ipra_ring)
        (Common.add_le_add (le_refl i) pos)
    have h := adjacent_score (le_succ_self i) ht ix nx
      (pick_lower i ig (span_pos G d e) ie live)
    have b := le_congr (Common.mul_one_right _) (.eqRefl _)
      (mul_le_mul_left two (height_pos live))
    ipra_rw [column_pos G d e pos] using [subst_score]
    exact le_trans h (mul_le_mul_right _ b)
  · have h := first_score (le_refl _) (seed_bound G live) nx
    ipra_rw [le_antisymm lo (zero_le _),column_zero] using [subst_column,subst_score]
    exact le_trans h (mul_le_mul_right _ (le_congr (one_mul _) (.eqRefl _)
      (mul_le_mul_right (height e d) Common.one_le_two)))

#print axioms column_ratio

end LeanProofs.IPRA.Analysis.RationalGaugeMinimum
