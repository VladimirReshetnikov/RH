import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterFractionalLogRetiming

/-! Primitive-recursive Gaussian names for the original fractional
Dirichlet coefficients and their logarithmic moments. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterFractionalLogName

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedFormulas (at1 at1_subst)
open LeanProofs.IPRA.Foundations.BoundedSyntax (pack projections projections_pack subst_pack)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_from_later_observations)
open GaussianRationalHorner (positive_product)
open GaussianEuclideanDistanceName (pointCN)
open GaussianExponentialReference (unit_monotone)
open CharacterRootPhaseCutoffs (phasePrecisionFloor subst_phasePrecisionFloor)
open GeneratedExponentTables (count subst_count)
open RawCharacterFractionalLogWeight (stride subst_stride)
open RawCharacterFractionalLogTail (stage subst_stage strideBudget subst_strideBudget)
open RawCharacterFractionalLogRetiming (clocks rowBudget subst_rowBudget two_cutoff_at_refined_clocks)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def source (q o a b den : PTm n) : Fm PTm n :=
  le one q ⋏ lt o (count q) ⋏ le one b ⋏ lt b a ⋏ le one den

ipra_subst source [subst_count,one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]

def tailIndex (s k b : PTm n) : PTm n := succ s+num 4*strideBudget k b

ipra_subst tailIndex [subst_strideBudget,PTm.subst_succ,PTm.subst_num]

def observationClock (s k b : PTm n) : PTm n :=
  let r := tailIndex s k b
  succ s+(num 7+stage r k b*rowBudget (r*stride k b) k)

ipra_subst observationClock [subst_tailIndex,subst_stage,subst_rowBudget,subst_stride,PTm.subst_succ,PTm.subst_num]

def characterClock (s : PTm n) : PTm n := num 552+phasePrecisionFloor s

ipra_subst characterClock [subst_phasePrecisionFloor,PTm.subst_num]

def sample (s q o a b u v den k : PTm n) : PTm n :=
  let d := observationClock s k b
  sum RawCharacterFractionalLogWeight.body (stage (tailIndex s k b) k b)
    (RawCharacterFractionalLogWeight.data q o (characterClock d) d d d a b u v den k)

ipra_subst sample [subst_sum,subst_stage,subst_tailIndex,subst_characterClock,subst_observationClock,
  RawCharacterFractionalLogWeight.subst_data]

private theorem tail_mono {s t : PTm n} (k b : PTm n) (h : Γ ⊢[PRAAx] le s t) :
    Γ ⊢[PRAAx] le (tailIndex s k b) (tailIndex t k b) :=
  add_le_add_right _ (Order.succ_le_succ h)

private theorem row_budget_mono {B D : PTm n} (k : PTm n) (h : Γ ⊢[PRAAx] le B D) :
    Γ ⊢[PRAAx] le (rowBudget B k) (rowBudget D k) := by
  unfold rowBudget GaussianRationalPowerDifference.budget
  exact Common.add_le_add
    (mul_le_mul_right _ (mul_le_mul_right _ (mul_le_mul_left k (pw_le_pw (pred k) h))))
    (mul_le_mul_right _ (pw_le_pw k h))

private theorem observation_mono {s t : PTm n} (k b : PTm n) (h : Γ ⊢[PRAAx] le s t) :
    Γ ⊢[PRAAx] le (observationClock s k b) (observationClock t k b) := by
  have e := mul_le_mul_right (stride k b) (tail_mono k b h)
  exact Common.add_le_add (Order.succ_le_succ h)
    (add_le_add_left (num 7) (Common.mul_le_mul (unit_monotone e) (row_budget_mono k e)))

private theorem character_mono {s t : PTm n} (h : Γ ⊢[PRAAx] le s t) :
    Γ ⊢[PRAAx] le (characterClock s) (characterClock t) :=
  add_le_add_left _ (add_le_add_right _ h)

private theorem euler_source (s q o a b den k : PTm n)
    (hs : Γ ⊢[PRAAx] source q o a b den) :
    let d := observationClock s k b
    Γ ⊢[PRAAx] RetainedPrimePowerEulerLine.source q o (characterClock d) d den := by
  let d := observationClock s k b
  let r := tailIndex s k b
  let D := stage r k b*rowBudget (r*stride k b) k
  exact .andI hs.andE₁ (.andI hs.andE₂.andE₁
    (.andI (le_add_right (num 552) (phasePrecisionFloor d))
      (.andI (le_trans (le_add_right (num 7) D) (le_add_left (num 7+D) (succ s)))
        hs.andE₂.andE₂.andE₂.andE₂)))

private theorem budget_clock (s L : PTm n) :
    Γ ⊢[PRAAx] le (L*unit s) (unit (s+L)) :=
  le_congr (mul_comm _ _) (pw_add two s L).eqSymm
    (mul_le_mul_left (unit s) (le_trans (le_succ_self L) (RationalClosure.succ_le_two_pow L)))

/-- Unit precision for actual later samples, on the computed cutoff and
all four computed observation clocks. -/
theorem later_sample (s t q o a b u v den k : PTm n)
    (hs : Γ ⊢[PRAAx] source q o a b den) (hst : Γ ⊢[PRAAx] le s t) :
    Γ ⊢[PRAAx] distanceBounded (sample t q o a b u v den k) (sample s q o a b u v den k)
      one (unit s) := by
  let r := tailIndex s k b
  let U := unit r
  let g := observationClock s k b
  let g' := observationClock t k b
  let V := unit g
  let A := stage r k b
  let A' := stage (tailIndex t k b) k b
  let C := num 4*strideBudget k b
  let D := A*rowBudget (r*stride k b) k
  have hg : Γ ⊢[PRAAx] le g g' := observation_mono k b hst
  have hcl : Γ ⊢[PRAAx] clocks g (characterClock g) (characterClock g') g g' g g' g g' :=
    .andI (le_add_left _ _) (.andI (character_mono hg) (.andI (le_refl _) (.andI hg
      (.andI (le_refl _) (.andI hg (.andI (le_refl _) hg))))))
  have hA : Γ ⊢[PRAAx] le A A' := unit_monotone (mul_le_mul_right (stride k b) (tail_mono k b hst))
  have cmp : Γ ⊢[PRAAx] distanceBounded (sample t q o a b u v den k) (sample s q o a b u v den k)
      (C*V+D*U) (U*V) :=
    two_cutoff_at_refined_clocks A' A r q o (characterClock g) (characterClock g') g g' g g' g g'
      a b u v den k g (euler_source s q o a b den k hs) (euler_source t q o a b den k hs)
      hs.andE₂.andE₂.andE₁ hs.andE₂.andE₂.andE₂.andE₁ hcl hA (le_refl _)
  have payC : Γ ⊢[PRAAx] le (C*unit (succ s)) U := budget_clock (succ s) C
  have payD : Γ ⊢[PRAAx] le (D*unit (succ s)) V :=
    le_trans (mul_le_mul_right (unit (succ s)) (le_add_left D (num 7)))
      (budget_clock (succ s) (num 7+D))
  have both : Γ ⊢[PRAAx] le ((C*V+D*U)*unit (succ s)) (two*(U*V)) :=
    le_congr (by ipra_ring) (by ipra_ring)
      (Common.add_le_add (mul_le_mul_right V payC) (mul_le_mul_right U payD))
  have near := distance_radius_mono _ _ _ _ _ _ (positive_product U V (unit_positive r) (unit_positive g))
    (unit_positive (succ s)) both cmp
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive (succ s)) (unit_positive s)
    (le_congr (.eqRefl _) ((mul_comm two (unit s)).eqTrans ((pw_succ two s).eqSymm.eqTrans (one_mul _).eqSymm))
      (le_refl (two*unit s))) near

def data (q o a b u v den k : PTm n) : PTm n := pack ![q,o,a,b,u,v,den,k]

ipra_subst data [subst_pack]

private def field (j : Fin 8) (x : PTm n) : PTm n := at1 (projections 8 j) x

private theorem subst_field {m : ℕ} (j : Fin 8) (f : Fin n → PTm m) (x : PTm n) :
    Syn.subst f (field j x) = field j (Syn.subst f x) := at1_subst _ _ _

private def packed (s x : PTm n) : PTm n :=
  sample s (field 0 x) (field 1 x) (field 2 x) (field 3 x) (field 4 x) (field 5 x) (field 6 x) (field 7 x)

ipra_subst packed [subst_field]

/-- A primitive-recursive program for the varying-real-part moment. -/
def nameF : PR 2 := PTm.toPR (packed (var 0) (var 1))

theorem sample_at (s q o a b u v den k : PTm n) :
    Γ ⊢[PRAAx] ap2 nameF s (data q o a b u v den k) ≐ sample s q o a b u v den k := by
  let xs : Fin 8 → PTm n := ![q,o,a,b,u,v,den,k]
  let x := pack xs
  have run : Γ ⊢[PRAAx] ap2 nameF s x ≐ packed s x := by
    simpa only [nameF,ap2,subst_packed,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using
      toPR_eq (Γ := Γ) (packed (var 0) (var 1) : PTm 2) ![s,x]
  have get (j : Fin 8) : Γ ⊢[PRAAx] field j x ≐ xs j := projections_pack xs j
  have read : Γ ⊢[PRAAx] packed s x ≐ sample s (xs 0) (xs 1) (xs 2) (xs 3)
      (xs 4) (xs 5) (xs 6) (xs 7) := by
    unfold packed
    ipra_congr (sample (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) : PTm 9)
      with [.eqRefl s,get 0,get 1,get 2,get 3,get 4,get 5,get 6,get 7]
  exact run.eqTrans (by simpa [xs] using read)

/-- The actual variable-order logarithmic head defines a regular
Gaussian name throughout the rational right half-plane. -/
theorem name_pointCN (q o a b u v den k : PTm n)
    (hs : Γ ⊢[PRAAx] source q o a b den) :
    Γ ⊢[PRAAx] pointCN nameF (data q o a b u v den k) := by
  let sh (x : PTm n) := Syn.shift (Syn.shift x)
  let Δ := (Γ.map Fm.shift).map Fm.shift
  let s : PTm (n+2) := var 1
  let t : PTm (n+2) := var 0
  have hs' : Δ ⊢[PRAAx] source (sh q) (sh o) (sh a) (sh b) (sh den) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_source] using hs.shift.shift
  have both := distance_from_later_observations
    (sample s (sh q) (sh o) (sh a) (sh b) (sh u) (sh v) (sh den) (sh k))
    (sample t (sh q) (sh o) (sh a) (sh b) (sh u) (sh v) (sh den) (sh k)) s t
    (later_sample s t _ _ _ _ _ _ _ _ hs'.wk Prf.hyp0)
    (later_sample t s _ _ _ _ _ _ _ _ hs'.wk Prf.hyp0)
  refine .allI (.allI ?_)
  simpa only [pointCN,s,t,sh,Syn.shift,subst_data,Δ,GaussianEuclideanPointDistance.unit,
    GaussianCoefficientNameBounds.unit] using
    distance_congr (sample_at s (sh q) (sh o) (sh a) (sh b) (sh u) (sh v) (sh den) (sh k)).eqSymm
      (sample_at t (sh q) (sh o) (sh a) (sh b) (sh u) (sh v) (sh den) (sh k)).eqSymm
      (.eqRefl _) (.eqRefl _) both

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterFractionalLogName
