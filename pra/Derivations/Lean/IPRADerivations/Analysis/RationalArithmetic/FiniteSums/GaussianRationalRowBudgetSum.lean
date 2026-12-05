import IPRADerivations.Core.BinderTactics
import IPRADerivations.Analysis.Names.Arithmetic.GaussianNameArithmetic
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalFiniteSum
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerDifference

/-! Accumulate per-row errors with a uniform denominator by summing
their actual integer numerators. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis.GaussianRationalRowBudgetSum

open_ipra
open GaussianNameArithmetic (sum_distance)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (qzero)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalPowerDifference (distance_refl_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rowBounds (f g w : PTm 2) (N x y z E D : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    distanceBounded (inst2 f (var 0) (Syn.shift x)) (inst2 g (var 0) (Syn.shift y))
      (inst2 w (var 0) (Syn.shift z)*Syn.shift E) (Syn.shift D))

ipra_subst rowBounds [Syn.subst_shift, Syn.shift_subst]

theorem row_at (f g w : PTm 2) (N x y z E D i : PTm n)
    (rows : Γ ⊢[PRAAx] rowBounds f g w N x y z E D) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] distanceBounded (inst2 f i x) (inst2 g i y) (inst2 w i z*E) D := by
  ipra_elim rows at i with [hi] using [rowBounds]

private def prefixLaw (f g w : PTm 2) (N x y z E D k : PTm n) : Fm PTm n :=
  le k N ⟶ distanceBounded (GaussianRationalFiniteSum.sum f k x) (GaussianRationalFiniteSum.sum g k y)
    (ap2 (sumF w) k z*E) D

ipra_subst prefixLaw

/-- A pointwise radius `w(i)*E/D` gives the exact summed radius
`(Σ w(i))*E/D` for the actual finite Gaussian sums. -/
theorem total_error (f g w : PTm 2) (N x y z E D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (rows : Γ ⊢[PRAAx] rowBounds f g w N x y z E D) :
    Γ ⊢[PRAAx] distanceBounded (GaussianRationalFiniteSum.sum f N x) (GaussianRationalFiniteSum.sum g N y)
      (ap2 (sumF w) N z*E) D := by
  let P := prefixLaw f g w (Syn.shift N) (Syn.shift x) (Syn.shift y) (Syn.shift z)
    (Syn.shift E) (Syn.shift D) (var 0)
  have upTo : Γ ⊢[PRAAx] prefixLaw f g w N x y z E D N := by
    ipra_qfind_at N with P (⟨le_QF _ _, le_QF _ _⟩) [P]
    · ipra_enter [inRange] using [prefixLaw]
      have cost := (congrMul (sum_zero (Γ := (le zero N)::Γ) w z) (.eqRefl E)).eqTrans (zero_mul E)
      exact distance_congr (GaussianRationalFiniteSum.sum_zero f x).eqSymm
        (GaussianRationalFiniteSum.sum_zero g y).eqSymm cost.eqSymm (.eqRefl D)
        (distance_refl_zero qzero D hD.wk)
    · ipra_step [previous] with [hD, rows] using [P, prefixLaw]
      ipra_enter [within] with [previous,hD,rows]
      let i : PTm (n+1) := var 0
      let Nx := Syn.shift N
      let x' := Syn.shift x
      let y' := Syn.shift y
      let z' := Syn.shift z
      let E' := Syn.shift E
      let D' := Syn.shift D
      have last := row_at f g w Nx x' y' z' E' D' i rows within
      have current := previous.impE (le_of_lt within)
      have total := sum_distance _ _ _ _ _ _ _ hD current last
      let Δ := le (succ i) Nx :: prefixLaw f g w Nx x' y' z' E' D' i :: Γ.map Fm.shift
      have budget := (add_mul (Γ := Δ) (ap2 (sumF w) i z') (inst2 w i z') E').eqSymm.eqTrans
        (congrMul (sum_succ' w i z').eqSymm (.eqRefl E'))
      exact distance_congr (GaussianRationalFiniteSum.sum_succ f i x').eqSymm
        (GaussianRationalFiniteSum.sum_succ g i y').eqSymm budget (.eqRefl D') total
  exact upTo.impE (le_refl _)

end LeanProofs.IPRA.Analysis.GaussianRationalRowBudgetSum
