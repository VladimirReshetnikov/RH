import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCenteredGrid
import IPRADerivations.Combinatorics.WeightedTests.MatrixCodeEnumeration

/-! # A dyadic bound on the simultaneous group order times the grid denominator

Each matrix tuple occupies at most `d*d*f` digits. The grid costs two
extra digits for its two centered factors, followed by the exponent
of the repetitions. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous

open_ipra
open LeanProofs.IPRA.Analysis.RationalCenteredFrame (gridDenominator)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p : PTm n}

theorem grid_scale_positive (d f e : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] le one (total q p d f * gridDenominator q p (pw q e * pw p e)) := by
  have pos {a : PTm n} (h : Γ ⊢[PRAAx] le two a) : Γ ⊢[PRAAx] le one (a*pred a) :=
    Common.one_le_mul _ _ (le_trans Common.one_le_two h)
      (Common.le_of_lt_succ (le_congr (.eqRefl _) (Common.pos_of_two_le h) h))
  have pow {a : PTm n} (h : Γ ⊢[PRAAx] le two a) := pw_one_le (le_trans Common.one_le_two h) e
  exact Common.one_le_mul _ _ (total_pos d f hq hp)
    (Common.one_le_mul _ _ (Common.one_le_mul _ _ (pos hq) (pos hp))
      (Common.one_le_mul _ _ (pow hq) (pow hp)))

theorem grid_scale_le (d f e : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] le (total q p d f * gridDenominator q p (pw q e * pw p e))
      (pw (q*p) (d*d*f+(two+e))) := by
  have sq {a : PTm n} (h : Γ ⊢[PRAAx] le two a) : Γ ⊢[PRAAx] le (a*pred a) (pw a two) :=
    le_congr (.eqRefl _) (Common.pw_two _).eqSymm
      (mul_le_mul_left a (le_of_lt (Common.pred_lt (Common.pos_of_two_le h))))
  have pair := Common.mul_le_mul (sq hq) (sq hp)
  have grid := mul_le_mul_right (pw q e*pw p e) pair
  refine le_congr (.eqRefl _) ?_ (Common.mul_le_mul (total_le q p d f) grid)
  exact ((pw_add (q*p) _ _).eqTrans (congrMul (.eqRefl _)
    ((pw_add (q*p) two e).eqTrans (congrMul (pw_mul_bases q p two) (pw_mul_bases q p e))))).eqSymm

theorem grid_scale_dyadic {d f e B : PTm n}
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hd : Γ ⊢[PRAAx] le one d) (hf : Γ ⊢[PRAAx] le one f)
    (he : Γ ⊢[PRAAx] le e (d*d*f))
    (bq : Γ ⊢[PRAAx] le q (pw two B)) (bp : Γ ⊢[PRAAx] le p (pw two B)) :
    Γ ⊢[PRAAx] le (total q p d f * gridDenominator q p (pw q e * pw p e))
      (pw two (num 8*B*(d*d*f))) := by
  have pos := Common.one_le_mul _ _ (Common.one_le_mul _ _ hd hd) hf
  have budget : Γ ⊢[PRAAx] le (d*d*f+(two+e)) (num 4*(d*d*f)) := by ipra_le! with [he,pos]
  have pair := le_congr (.eqRefl _) (pw_add two B B).eqSymm (Common.mul_le_mul bq bp)
  have bound := le_trans (pw_le_pw (d*d*f+(two+e)) pair)
    (pw_le_pw_exp (pw_one_le Common.one_le_two (B+B)) budget)
  exact le_trans (grid_scale_le d f e hq hp) (le_congr (.eqRefl _)
    ((pw_pow _ _ _).eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl two))) bound)

#print axioms grid_scale_positive
#print axioms grid_scale_le
#print axioms grid_scale_dyadic

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
