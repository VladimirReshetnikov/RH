import IPRADerivations.Core.Chain
import IPRADerivations.Analysis.Polynomials.Translation.ChartRecentringExpansion

/-!
# The recentring reduced to the head of the recentred polynomial

The exact expansion splits at degree `d′ ≤ d`. A bound for the difference
between the new polynomial and the head through degree `d′` is therefore a
bound for the difference after adding back the tail on both sides.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.Analysis.ChartRecentringHead

open_ipra
open GaussianCoefficientNameBounds (unit subst_unit)
open GaussianDominantPairAlgebra (radiusPoint subst_radiusPoint)
open GaussianRationalHorner (qadd qmul evaluate)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalSyntheticDivision (qsub_congr)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalFiniteProduct (offset_at)
open GaussianLaplaceCoefficientBuffer (buffer subst_buffer)
open ChartRecentringTail (tailValue tailBody tailData tail_body_at subst_tailData subst_tailValue)
open ChartRecentringBinomial (chartPoint)
open ChartRecentringExpansion (chart_expansion tail_term_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Head and tail -/

/-- The head `H_(d')(v) = ∑_{i ≤ d'} r_i v^i` of the recentred polynomial of degree `d`. -/
def headValue (weight argument : PTm 2) (M d d' y v : PTm n) : PTm n :=
  sum (tailBody weight argument) (succ d') (tailData zero v d M y)
ipra_subst headValue [subst_sum,subst_tailData]

theorem tail_shift_entry (weight argument : PTm 2) (M d d' y v j : PTm n) :
    Γ ⊢[PRAAx] inst2 (offB (tailBody weight argument)) j (pairT (succ d') (tailData zero v d M y)) ≐
      inst2 (tailBody weight argument) j (tailData (succ d') v d M y) :=
  ipra_chain [offset_at _ _ _ _, tail_body_at weight argument zero v d M y (succ d'+j),
    tail_term_congr weight argument M d y v (zero_add _),
    (tail_body_at weight argument (succ d') v d M y j).eqSymm]

/-- `∑_{i ≤ d} r_i v^i = H_(d')(v) + T_(d'+1)(v)` for `d' ≤ d`. -/
theorem chart_split (weight argument : PTm 2) (M d d' y v : PTm n) (h : Γ ⊢[PRAAx] le d' d) :
    Γ ⊢[PRAAx] tailValue weight argument M d zero y v ≐
      qadd (headValue weight argument M d d' y v) (tailValue weight argument M d (succ d') y v) := by
  have hSplit := (monus_zero (Γ := Γ) (succ d)).eqTrans (eq_add_of_le (Common.lt_succ_of_le h))
  ipra_qsum_split with hSplit using [tailValue]
  refine GaussianRationalSyntheticDivision.qadd_congr (.eqRefl _) ?_
  ipra_qsum_congr [_hj] using [tailValue]
  exact (offset_at _ _ _ _).eqSymm.eqTrans (tail_shift_entry weight argument _ _ _ _ _ (var 0))

/-- `F_M((4+v)/8) = H_(d')(v) + T_(d'+1)(v)` for `d' ≤ d`. -/
theorem chart_head_tail (weight argument : PTm 2) (M d d' y v : PTm n) (h : Γ ⊢[PRAAx] le d' d) :
    Γ ⊢[PRAAx] evaluate (buffer weight argument d M y) (chartPoint v) ≐
      qadd (headValue weight argument M d d' y v) (tailValue weight argument M d (succ d') y v) :=
  (chart_expansion weight argument M d y v).eqTrans (chart_split weight argument M d d' y v h)

/-! ### The recentring from the head -/

/-- `(X + T) - (H + T) = X - H`. -/
theorem qsub_add_right (X H T : PTm n) : Γ ⊢[PRAAx] qsub (qadd X T) (qadd H T) ≐ qsub X H := by ipra_gauss_eq

/-- The recentring (named hypothesis): for every `v` with `|v| ≤ 1`,
`|F'_M(v/8) + T_(d'+1)(v) - F_M((4+v)/8)| ≤ 2^-(k+3)`, where `F'_M` is the Taylor polynomial of
degree `d'` of the window `M` at the datum `y'` and `F_M` that of degree `d` at the datum `y`. -/
def chartRecentring (weight argument : PTm 2) (M d d' y y' k : PTm n) : Fm PTm n := .all
  (bounded (var 0) one one ⟶
    distanceBounded
      (qadd (evaluate (buffer weight argument (Syn.shift d') (Syn.shift M) (Syn.shift y'))
          (qmul (radiusPoint one (num 8)) (var 0)))
        (tailValue weight argument (Syn.shift M) (Syn.shift d) (succ (Syn.shift d')) (Syn.shift y) (var 0)))
      (evaluate (buffer weight argument (Syn.shift d) (Syn.shift M) (Syn.shift y))
        (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) (var 0))))
      one (unit (succ (Syn.shift k+two))))
ipra_subst chartRecentring [Syn.shift_subst,Syn.subst_shift]

theorem recentring_at (weight argument : PTm 2) (M d d' y y' k v : PTm n)
    (h : Γ ⊢[PRAAx] chartRecentring weight argument M d d' y y' k) (hv : Γ ⊢[PRAAx] bounded v one one) :
    Γ ⊢[PRAAx] distanceBounded
      (qadd (evaluate (buffer weight argument d' M y') (qmul (radiusPoint one (num 8)) v))
        (tailValue weight argument M d (succ d') y v))
      (evaluate (buffer weight argument d M y) (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v)))
      one (unit (succ (k+two))) := by
  ipra_elim h at v with [hv] using [chartRecentring]

/-- The kernel recentring (named statement): for every `v` with `|v| ≤ 1`,
`|F'_M(v/8) - H_(d')(v)| ≤ 2^-(k+3)`, where `F'_M` is the Taylor polynomial of degree `d'` of the
window `M` at the datum `y'` and `H_(d')` the head of degree `d'` of the recentred Taylor polynomial
of degree `d` at the datum `y`. -/
def kernelRecentring (weight argument : PTm 2) (M d d' y y' k : PTm n) : Fm PTm n := .all
  (bounded (var 0) one one ⟶
    distanceBounded
      (evaluate (buffer weight argument (Syn.shift d') (Syn.shift M) (Syn.shift y')) (qmul (radiusPoint one (num 8)) (var 0)))
      (headValue weight argument (Syn.shift M) (Syn.shift d) (Syn.shift d') (Syn.shift y) (var 0))
      one (unit (succ (Syn.shift k+two))))
ipra_subst kernelRecentring [Syn.shift_subst,Syn.subst_shift]

theorem kernel_at (weight argument : PTm 2) (M d d' y y' k v : PTm n)
    (h : Γ ⊢[PRAAx] kernelRecentring weight argument M d d' y y' k) (hv : Γ ⊢[PRAAx] bounded v one one) :
    Γ ⊢[PRAAx] distanceBounded (evaluate (buffer weight argument d' M y') (qmul (radiusPoint one (num 8)) v))
      (headValue weight argument M d d' y v) one (unit (succ (k+two))) := by
  ipra_elim h at v with [hv] using [kernelRecentring]

theorem recentring_point (weight argument : PTm 2) (M d d' y y' k v : PTm n) (h : Γ ⊢[PRAAx] le d' d)
    (kernel : Γ ⊢[PRAAx] distanceBounded (evaluate (buffer weight argument d' M y') (qmul (radiusPoint one (num 8)) v))
      (headValue weight argument M d d' y v) one (unit (succ (k+two)))) :
    Γ ⊢[PRAAx] distanceBounded
      (qadd (evaluate (buffer weight argument d' M y') (qmul (radiusPoint one (num 8)) v))
        (tailValue weight argument M d (succ d') y v))
      (evaluate (buffer weight argument d M y) (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v)))
      one (unit (succ (k+two))) :=
  bound_congr ((qsub_add_right _ _ _).eqSymm.eqTrans
    (qsub_congr (.eqRefl _) (chart_head_tail weight argument M d d' y v h).eqSymm)) (.eqRefl _) (.eqRefl _) kernel

/-- The full recentring from the kernel recentring, for `d' ≤ d`. -/
theorem recentring_of_kernel (weight argument : PTm 2) (M d d' y y' k : PTm n) (h : Γ ⊢[PRAAx] le d' d)
    (kernel : Γ ⊢[PRAAx] kernelRecentring weight argument M d d' y y' k) :
    Γ ⊢[PRAAx] chartRecentring weight argument M d d' y y' k := by
  unfold chartRecentring
  ipra_enter [hv] with [h,kernel] using [subst_kernelRecentring,subst_buffer,subst_radiusPoint,subst_unit,
    subst_tailValue,PTm.subst_num]
  exact recentring_point weight argument _ _ _ _ _ _ (var 0) h (kernel_at weight argument _ _ _ _ _ _ (var 0) kernel hv)

#print axioms chart_head_tail
#print axioms recentring_of_kernel

end LeanProofs.IPRA.Analysis.ChartRecentringHead
