import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalCirclePosition
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalCircleSeparations
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerOrder

/-!
# Separation supplied by the canonical RH grid and by the actual barrier

For `S = 2·((N+1)·t)·(Gn+1)` and live columns between `S/2` and `N·2t·(Gn+1)`,
a live column has distance at least `1/2` from the origin and `1/(N+1)`
from the point `1`. Its upper and lower vertices also satisfy the
vertical radius bound at every report height.

The barrier of order `j` is `β = 1 − j/(2j+2) = 1/2 + 1/(2(j+1))`.
For `H ≤ j+1`, every centre at real part at least `1/2 + 1/H` is
separated from that barrier by `1/(2H)`. Its representation is exact
at the product of the mesh denominator and `2(j+1)`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalCircleCanonicalGrid

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (code eval_re_code eval_im_code)
open GaussianRootAlgebra (equal_of_values re_scale im_scale)
open GaussianRationalHorner (qadd represents ofGaussian_represents represents_congr represents_rescale)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalLowerOrder (lower_mono)
open GaussianRationalMetric (qsub bounded)
open GaussianRationalReciprocal (qone)
open GaussianRationalSyntheticDivision (qsub_congr)
open QuarticTaylorCoefficientProgram (anchor)
open QuadraticRightBoxGrid (centeredVertex)
open RationalIntegerNormalization (normalize)
open RetainedHorizontalContourGeometry (centered subst_centered)
open VerticalCirclePosition (radiusNumerator vertex mirror_vertex)
open VerticalCircleSeparations (horizontal_gap real_pole_separations)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" x:max => Groth.ι (IPRA.Q.mk Γ x)

/-- The column bounds of `StripGridChoice.nearOneGrid` give both real edges
and the displacement needed at the left edge. -/
theorem column_guards (N t Gn i : PTm n) (ht : Γ ⊢[PRAAx] le one t)
    (hlo : Γ ⊢[PRAAx] le ((succ N*t)*succ Gn) i)
    (hhi : Γ ⊢[PRAAx] le i (N*(two*(t*succ Gn)))) :
    let S := two*((succ N*t)*succ Gn)
    Γ ⊢[PRAAx] le one S ⋏ le S (two*i) ⋏ le (i+two*(t*succ Gn)) S := by
  have hs := Common.one_le_mul (succ N*t) (succ Gn)
    (Common.one_le_mul (succ N) t (Common.one_le_succ N) ht) (Common.one_le_succ Gn)
  refine .andI (Common.one_le_mul two _ Common.one_le_two hs) (.andI ?_ ?_)
  · ipra_le 2 * sl hlo
  · ipra_le sl hhi

/-- The origin and `s = 1` have uniform separation at every live column of
`nearOneGrid`, on both vertical meshes. -/
theorem unit_poles (J N t Gn i up down : PTm n) (ht : Γ ⊢[PRAAx] le one t)
    (hlo : Γ ⊢[PRAAx] le ((succ N*t)*succ Gn) i)
    (hhi : Γ ⊢[PRAAx] le i (N*(two*(t*succ Gn)))) :
    let S := two*((succ N*t)*succ Gn)
    let c := centered J i S up down
    let r0 := centered J zero one zero zero
    Γ ⊢[PRAAx] lower (qsub c r0) one two ⋏ lower (qsub c (qadd r0 qone)) one (succ N) := by
  let A := (succ N*t)*succ Gn
  let S := two*A
  let g := two*(t*succ Gn)
  have guards := column_guards N t Gn i ht hlo hhi
  have ha : Γ ⊢[PRAAx] le A i := hlo
  have p := real_pole_separations J S i up down zero A g zero guards.andE₁ ha guards.andE₂.andE₂
    (le_congr (by ipra_ring) (.eqRefl _) (zero_le i))
  exact .andI (lower_mono _ _ _ one two guards.andE₁ Common.one_le_two (by dsimp only [S, A, g]; ipra_le 0) p.andE₁)
    (lower_mono _ _ _ one (succ N) guards.andE₁ (Common.one_le_succ N) (by dsimp only [S, A, g]; ipra_le 0) p.andE₂.andE₁)

/-- Both vertical vertices at a live column and report height are inside
`anchor J − 15/32`. -/
theorem vertex_radii (J N t Gn i j : PTm n) (ht : Γ ⊢[PRAAx] le one t)
    (hlo : Γ ⊢[PRAAx] le ((succ N*t)*succ Gn) i)
    (hhi : Γ ⊢[PRAAx] le i (N*(two*(t*succ Gn))))
    (hj : Γ ⊢[PRAAx] le j ((J+two)*(two*((succ N*t)*succ Gn)))) :
    let S := two*((succ N*t)*succ Gn)
    Γ ⊢[PRAAx] bounded (centeredVertex J S zero i j) (radiusNumerator J) (num 32) ⋏
      bounded (pairT (normalize (⟨i, S*anchor J⟩ : ZT n) S) (normalize (⟨zero, j⟩ : ZT n) S))
        (radiusNumerator J) (num 32) := by
  let S := two*((succ N*t)*succ Gn)
  have guards := column_guards N t Gn i ht hlo hhi
  have hLow : Γ ⊢[PRAAx] le S (two*i) := guards.andE₂.andE₁
  have hHigh : Γ ⊢[PRAAx] le i (num 4*S) := by
    dsimp only [S]
    ipra_le sl guards.andE₂.andE₂ + 3 * 𝔞 (two*((succ N*t)*succ Gn)) + 𝔞 (two*(t*succ Gn))
  exact .andI (vertex J S i j _ guards.andE₁ (eq_add_of_le hLow) hHigh hj)
    (mirror_vertex J S i j _ guards.andE₁ (eq_add_of_le hLow) hHigh hj)

private theorem centered_rescaled (J i S up down M : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] represents (centered J i S up down)
      (code ⟨i*M,(S*M)*anchor J⟩ ⟨up*M,down*M⟩) (S*M) := by
  let a : PTm n := code ⟨i,S*anchor J⟩ ⟨up,down⟩
  have ha := ofGaussian_represents (Γ := Γ) a S hS
  refine represents_congr (.eqRefl _) ?_ (.eqRefl _) (represents_rescale _ a S M ha)
  apply equal_of_values
  · simp only [a, re_scale, eval_re_code]
    simp only [ZT.toZ]
    ipra_simps
    ring
  · simp only [a, im_scale, eval_im_code]
    simp only [ZT.toZ]
    ipra_simps
    ring

/-- The actual barrier of order `j` is separated by `1/(2H)` when
`H ≤ j+1` and the grid column lies at or to the right of `1/2 + 1/H`. -/
theorem order_barrier (J S i up down j H : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le one H)
    (hj : Γ ⊢[PRAAx] le H (succ j))
    (hcol : Γ ⊢[PRAAx] le (H*S+two*S) (two*H*i)) :
    Γ ⊢[PRAAx] lower (qsub (centered J i S up down)
      (centered J (succ (succ j)) (two*succ j) zero zero)) one (two*H) := by
  let B := succ j
  let V := two*B
  let X := i*V
  let Y := succ B*S
  let D := S*V
  let g := monus X Y
  have hV : Γ ⊢[PRAAx] le one V := Common.one_le_mul two B Common.one_le_two (Common.one_le_succ j)
  have hD := Common.one_le_mul S V hS hV
  have cross : Γ ⊢[PRAAx] le (H*Y+B*S) (H*X) := by
    dsimp only [X,Y,B,V]
    ipra_le 𝔞 (succ j) * sl hcol + 𝔞 S * sl hj
  have ordered : Γ ⊢[PRAAx] le Y X :=
    mul_le_cancel_at (Common.pos_of_one_le hH) (le_trans (le_add_right _ _) cross)
  have gapEq := natEq (eq_add_of_le ordered)
  have eD : Γ ⊢[PRAAx] D ≐ two*(B*S) := by dsimp only [D,V]; ipra_ring
  have paid' : Γ ⊢[PRAAx] le (two*(B*S)) (g*(two*H)) := by
    ipra_le 2 * sl cross with 2 * 𝔞 H * gapEq
  have paid := le_congr ((one_mul D).eqTrans eD).eqSymm (.eqRefl _) paid'
  have hc := centered_rescaled J i S up down V hS
  have hb := centered_rescaled J (succ B) V zero zero S hV
  have hr : Γ ⊢[PRAAx] represents (centered J (succ B) V zero zero)
      (code (⟨Y,D*anchor J⟩ : ZT n) ⟨zero*S,zero*S⟩) D := by
    refine represents_congr (.eqRefl _) ?_ (mul_comm _ _) hb
    apply equal_of_values
    · simp only [Y, D, eval_re_code]
      simp only [ZT.toZ]
      ipra_simps
      ring
    · simp only [eval_im_code]
  have hl := horizontal_gap _ _ J D X Y g _ _ hD hc hr (le_add_right g (monus Y X))
  exact lower_mono _ _ _ one (two*H) hD (Common.one_le_mul _ _ Common.one_le_two hH) paid hl

/-- With `H = 256T`, this is the fixed barrier separation for the left
column `1/2 + 1/(256T)` of `StripGridChoice.nearOneGrid`. -/
theorem fixed_offset_barrier (J H N t Gn i up down : PTm n)
    (hH : Γ ⊢[PRAAx] le one H) (ht : Γ ⊢[PRAAx] le one t)
    (hcol : Γ ⊢[PRAAx] le (((succ N*(H*t))*succ Gn)+two*((succ N*t)*succ Gn)) i) :
    let S := two*((succ N*(H*t))*succ Gn)
    Γ ⊢[PRAAx] lower (qsub (centered J i S up down)
      (centered J (succ H) (two*H) zero zero)) one (two*H) := by
  let S := two*((succ N*(H*t))*succ Gn)
  have hHt := Common.one_le_mul H t hH ht
  have hS : Γ ⊢[PRAAx] le one S :=
    Common.one_le_mul two _ Common.one_le_two (Common.one_le_mul _ _
      (Common.one_le_mul _ _ (Common.one_le_succ N) hHt) (Common.one_le_succ Gn))
  have hB := (Common.pos_of_one_le hH).eqSymm
  have hLow : Γ ⊢[PRAAx] le (H*S+two*S) (two*H*i) := by
    dsimp only [S]
    ipra_le 2 * 𝔞 H * sl hcol
  have h := order_barrier J S i up down (pred H) H hS hH (le_congr (.eqRefl _) hB.eqSymm (le_refl _)) hLow
  have substBarrier : Γ ⊢[PRAAx] centered J (succ (succ (pred H))) (two*succ (pred H)) zero zero ≐
      centered J (succ H) (two*H) zero zero := by
    ipra_congr (centered (var 0) (var 1) (var 2) zero zero : PTm 3)
      with [.eqRefl _, congrSucc hB, congrMul (.eqRefl _) hB] using [subst_centered]
  exact lower_congr (qsub_congr (.eqRefl _) substBarrier) (.eqRefl _) (.eqRefl _) h

/-- The three explicit-pole guards on the fixed-offset near-one grid,
with a positive separation independent of the mesh fineness at each pole. -/
theorem fixed_offset_poles (J H N t Gn i up down : PTm n)
    (hH : Γ ⊢[PRAAx] le one H) (ht : Γ ⊢[PRAAx] le one t)
    (hlo : Γ ⊢[PRAAx] le (((succ N*(H*t))*succ Gn)+two*((succ N*t)*succ Gn)) i)
    (hhi : Γ ⊢[PRAAx] le i (N*(two*((H*t)*succ Gn)))) :
    let S := two*((succ N*(H*t))*succ Gn)
    let c := centered J i S up down
    let r0 := centered J zero one zero zero
    let rb := centered J (succ H) (two*H) zero zero
    Γ ⊢[PRAAx] lower (qsub c r0) one two ⋏
      lower (qsub c (qadd r0 qone)) one (succ N) ⋏
      lower (qsub c rb) one (two*H) := by
  have ends := unit_poles J N (H*t) Gn i up down (Common.one_le_mul H t hH ht)
    (le_trans (le_add_right _ _) hlo) hhi
  exact .andI ends.andE₁ (.andI ends.andE₂ (fixed_offset_barrier J H N t Gn i up down hH ht hlo))

#print axioms column_guards
#print axioms unit_poles
#print axioms vertex_radii
#print axioms order_barrier
#print axioms fixed_offset_barrier
#print axioms fixed_offset_poles

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalCircleCanonicalGrid
