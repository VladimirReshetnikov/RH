import IPRADerivations.Analysis.Polynomials.Evaluation.GaussianPolynomialDisk
import IPRADerivations.Analysis.Polynomials.Translation.ChartRecentringBinomial
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics

/-! On the unit disk the two arguments v/8 and (4+v)/8 differ by 1/2.
Compare two polynomial tables in those coordinates and transport a bound to the next disk. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.ChartOverlap

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianCoefficientNameBounds (unit)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianPolynomialDisk (diskCap disk_cap_at subst_diskCap disk_cap_mono)
open GaussianRationalHorner (canonical evaluate qadd qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalTranslation (translated translation_evaluation)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The next centre `1/2` in the current chart. -/
def half : PTm n := radiusPoint one two

/-- The table about the next centre: `P(1/2 + ·)`. -/
def nextTable (P d : PTm n) : PTm n := translated P d half

ipra_subst half
ipra_subst nextTable

theorem two_positive : Γ ⊢[PRAAx] le one (two : PTm n) := Common.one_le_two
theorem eight_positive : Γ ⊢[PRAAx] le one (num 8 : PTm n) := by ipra_metric_pos

theorem half_canonical : Γ ⊢[PRAAx] canonical (half : PTm n) :=
  GaussianRationalHorner.ofGaussian_canonical _ _ two_positive

/-! ## The table about the next centre -/

theorem cap_shrink (P L M : PTm n) (cap : Γ ⊢[PRAAx] diskCap P (two*L+one) one M one) :
    Γ ⊢[PRAAx] diskCap P (two*L) one M one := by
  exact disk_cap_mono P _ _ M (le_add_right _ one) cap

theorem next_cap_point (P d L M w : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ d)
    (cap : Γ ⊢[PRAAx] diskCap P (two*L+one) one M one) (hw : Γ ⊢[PRAAx] bounded w (two*L) one) :
    Γ ⊢[PRAAx] bounded (evaluate (nextTable P d) w) M one := by
  have hh : Γ ⊢[PRAAx] bounded half one two := radius_bounded one two two_positive
  ipra_rw [translation_evaluation P d half w hP] using [nextTable]
  exact disk_cap_at _ _ _ _ _ _ cap (by ipra_bound_arith with [hh, hw])

theorem next_cap (P d L M : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ d)
    (cap : Γ ⊢[PRAAx] diskCap P (two*L+one) one M one) :
    Γ ⊢[PRAAx] diskCap (nextTable P d) (two*L) one M one := by
  unfold diskCap
  ipra_enter [hw] with [hP,cap] using [subst_length,subst_diskCap,subst_nextTable]
  exact next_cap_point _ _ _ _ (var 0) hP cap hw

/-! ## The chart points -/

/-- `1/2 + v/8 = (4+v)/8`. -/
theorem point_identity (v : PTm n) :
    Γ ⊢[PRAAx] qadd half (qmul (radiusPoint one (num 8)) v) ≐
      qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v) := by
  exact (GaussianReciprocalHorner.qadd_commutative _ _).eqTrans
    (ChartRecentringBinomial.chart_point_split v).eqSymm

theorem new_point_bound (v : PTm n) (hv : Γ ⊢[PRAAx] bounded v one one) :
    Γ ⊢[PRAAx] bounded (qmul (radiusPoint one (num 8)) v) (num 10) (num 16) := by
  ipra_bound_arith with [radius_bounded one (num 8) eight_positive, hv]

theorem old_point_bound (v : PTm n) (hv : Γ ⊢[PRAAx] bounded v one one) :
    Γ ⊢[PRAAx] bounded (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v))
      (num 10) (num 16) := by
  ipra_bound_arith with [radius_bounded one (num 8) eight_positive, radius_bounded (num 8) two two_positive, hv]

/-- The polynomial `New` in the coordinate of the next center agrees with the polynomial `Old`
in the coordinate of the current center within `2^-e` on the inner disk about the next center:
`|New(v/8) - Old((4+v)/8)| ≤ 2^-e` for `|v| ≤ 1`. -/
def chartOverlap (New Old e : PTm n) : Fm PTm n := .all
  (bounded (var 0) one one ⟶
    distanceBounded (evaluate (Syn.shift New) (qmul (radiusPoint one (num 8)) (var 0)))
      (evaluate (Syn.shift Old) (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) (var 0))))
      one (unit (Syn.shift e)))
ipra_subst chartOverlap [Syn.shift_subst,Syn.subst_shift]

theorem overlap_at (New Old e v : PTm n) (h : Γ ⊢[PRAAx] chartOverlap New Old e)
    (hv : Γ ⊢[PRAAx] bounded v one one) :
    Γ ⊢[PRAAx] distanceBounded (evaluate New (qmul (radiusPoint one (num 8)) v))
      (evaluate Old (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v))) one (unit e) := by
  ipra_elim h at v with [hv] using [chartOverlap]

#print axioms next_cap
#print axioms point_identity
#print axioms old_point_bound

end LeanProofs.IPRA.Analysis.ChartOverlap
