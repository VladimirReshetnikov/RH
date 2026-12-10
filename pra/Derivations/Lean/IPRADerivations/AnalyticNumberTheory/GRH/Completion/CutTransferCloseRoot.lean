import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CutTransferCut
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.StageClosenessPoint

/-!
# Closeness of the two principal tables at a crossed root of the pinned stage

`CutTransferCut.TablesClose Γ n₀ y q k' e F` is one of the four named hypotheses of the cut transfer
(`CutTransferCut.cut_transfer`). This module derives it, for every stage `k'` not below the pinned
stage, from `StageClosenessPoint.point_closeness_succ`. The three bounds on the point that
`point_closeness_succ` requires are derived from the context of the root.

Notation. `J` a chart level, `A = anchor J = 1024·(J+12)²`. A canonical Gaussian rational `r` is the
chart coordinate of `s = r + A`; `d = rawDen r`, `x = rootAbscissa J r` (`Re s = x/d`),
`p = imagPositive r`, `m = imagNegative r` (`Im s = (p − m)/d`). `S`, `X`, `U` are the marks of a
rectangle `X/S < Re s < 2`, `|Im s| < U/S` (`strictInterior J S X U r`), `T` a length term.
`k = pinnedStage n₀ y q = reportSplitStage q (reportJT q y) (reportLT n₀)`.

## Results

For a canonical `r` strictly inside a rectangle with `U ≤ S·(J+1)` and to the right of the cut,
`(8T+1)·d < 16T·x` (`Re s > 1/2 + 1/(16T)`; only `Re s > 1/2` is used):

* `half_of_cut`: `d ≤ 2x` (`Re s ≥ 1/2`).
* `root_real_numerator`: `rootAbscissa J r = realNumerator A r` (the two readings of `Re s`).
* `interior_radius`: `|r| ≤ A − 1/4` (`|r|² = (A − Re s)² + (Im s)²`, `1/2 ≤ Re s ≤ 2`,
  `|Im s| ≤ J+1`, `16·(J+1)² ≤ 4A − 1`).
* `interior_coordinate`: `|s| ≤ A`, in the form `bounded ((s − 1) + 1) A 1` with
  `s − 1 = regularizingFactor A r` (`|s|² = (Re s)² + (Im s)² ≤ 4 + (J+1)² ≤ A²`).
* `interior_point_guards`: the three hypotheses `hrad`, `hhalf`, `hs` of
  `StageClosenessPoint.point_closeness_succ` together.
* `subst_stageCost`: `StageClosenessLater.stageCost` commutes with substitution.
* `tables_close_at_root`: for `100 ≤ n₀`, `1 ≤ q` and `pinnedStage n₀ y q ≤ k'`,

      `TablesClose Γ n₀ y q k' (2·stageCost q J) 2^(k+1)`,   `J = reportJT q y`,

  i.e. `|T_{k'+1}(r) − T_{k+1}(r)| ≤ 2·stageCost q J / 2^(k+1)` at every crossed root `r` of the
  pinned stage right of the cut. All three point bounds are derived; no hypothesis on the point
  remains.

Not proved here: closeness for a stage `k'` below the pinned stage (the hypothesis `hk`; the
unordered form `StageClosenessPoint.point_closeness` would give `E/2^(k+1) + E/2^(k'+1)`); the other
three hypotheses of the cut transfer.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CutTransferCloseRoot

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Probability.Variance (ad)
open LeanProofs.IPRA.Probability.MedianWeighted (ad_le_of)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open ComplexLogarithmRemainder (re im normSq normSq_eval eval_re_code eval_im_code)
open CountedDiskPrincipalBoundaryCoordinates (read_from_radius imaginaryNegative imaginaryPositive
  realNumerator)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianDominantPairAlgebra (radius_represents radiusNumerator)
open GaussianRationalHorner (canonical evaluate qadd qadd_represents ofGaussian_represents)
open GaussianRationalL1 (rawGaussian rawDen raw_den_positive raw_represents)
open GaussianRationalMetric (bounded distanceBounded bounded_of_cleared)
open GaussianRationalReciprocal (bound_congr qone)
open GaussianRootAlgebra (re_add im_add)
open OneSidedReportScaleTerms (reportJT reportLT)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open PrincipalMeanFreePrefix (regularizingFactor)
open PrincipalRawWeightDefect (chart_coordinate)
open PrincipalTaylorSplit (source)
open QuarticTaylorCoefficientProgram (anchor)
open QuarticTaylorBudgets (anchor_positive anchor_eq_square)
open RawCharacterNamedRationalPower (weightCoordinate)
open RawCharacterWeightedPhaseAgreement (coordinate ordinate)
open RetainedInteriorKernelCoordinates (rootAbscissa)
open RetainedInteriorRootSquare (strictInterior realPositive realNegative imagPositive imagNegative)
open StageClosenessLater (stageCost)
open StageClosenessPoint (sixteenth_radius point_closeness_succ)
open CutTransferNear (interior_coordinates)
open RHRootGuardExclusion (roots rectS rectX rectU rootContext root_interior)
open CutTransferCut (TablesClose pinnedStage context_guards crossed_root_position
  subst_reportSplitStage)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Arithmetic -/

/-- `Re s > 1/2 + 1/(16T)` gives `Re s ≥ 1/2`: from `(8T+1)·d < 16T·x`, `d ≤ 2x`. -/
theorem half_of_cut (T d x : PTm n)
    (cut : Γ ⊢[PRAAx] lt ((num 8*T+one)*d) ((num 16*T)*x)) : Γ ⊢[PRAAx] le d (two*x) := by
  refine (lt_or_le (two*x) d).orE ?_ Prf.hyp0
  have a : lt (two*x) d :: Γ ⊢[PRAAx] le ((num 8*T)*(two*x)) ((num 8*T)*d) :=
    mul_le_mul_left (num 8*T) (le_of_lt Prf.hyp0)
  have b : lt (two*x) d :: Γ ⊢[PRAAx] le ((num 16*T)*x) ((num 8*T+one)*d) := by
    ipra_le! with [a]
  exact le_lt_absurd _ b cut.wk

/-- `16·(J+1)² ≤ 4A − 1`. -/
theorem anchor_room (J : PTm n) :
    Γ ⊢[PRAAx] le (num 16*(succ J*succ J)) (monus (num 4*anchor J) one) := by
  have hA := anchor_positive (Γ := Γ) J
  have h4 : Γ ⊢[PRAAx] le one (num 4*anchor J) :=
    Common.one_le_mul _ _ (Common.one_le_succ (num 3)) hA
  have e4 := eq_add_of_le h4
  have sq := anchor_eq_square (Γ := Γ) J
  have s : Γ ⊢[PRAAx] le (num 16*(succ J*succ J)+one) (num 4*anchor J) := by
    ipra_le! with [sq]
  exact le_of_add_le_add_right (c := one)
    (le_congr (.eqRefl _) (e4.eqTrans (add_comm _ _)) s)

/-- `4 + (J+1)² ≤ A·A`. -/
theorem anchor_square_room (J : PTm n) :
    Γ ⊢[PRAAx] le (num 4+succ J*succ J) (anchor J*anchor J) := by
  have hA := anchor_positive (Γ := Γ) J
  have sq := anchor_eq_square (Γ := Γ) J
  have s : Γ ⊢[PRAAx] le (num 4+succ J*succ J) (anchor J) := by
    ipra_le! with [sq]
  exact le_trans s (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (anchor J) hA))

/-- The squared norm: `m + d ≤ R·d`, `i ≤ H·d` and `16·H² ≤ R` give `m² + 16·i² ≤ R²·d²`. -/
theorem norm_fit (m d R i H : PTm n)
    (h₁ : Γ ⊢[PRAAx] le (m+d) (R*d)) (hI : Γ ⊢[PRAAx] le i (H*d))
    (hH : Γ ⊢[PRAAx] le (num 16*(H*H)) R) :
    Γ ⊢[PRAAx] le (m*m+num 16*(i*i)) ((R*R)*(d*d)) := by
  have a₁ : Γ ⊢[PRAAx] le (m*m) (m*(R*d)) :=
    mul_le_mul_left m (le_trans (le_add_right m d) h₁)
  have a₂ : Γ ⊢[PRAAx] le ((m+d)*(R*d)) ((R*d)*(R*d)) := mul_le_mul_right (R*d) h₁
  have a₃ : Γ ⊢[PRAAx] le (i*i) ((H*d)*(H*d)) := Common.mul_le_mul hI hI
  have a₄ : Γ ⊢[PRAAx] le ((num 16*(H*H))*(d*d)) (R*(d*d)) := mul_le_mul_right (d*d) hH
  ipra_le! with [a₁, a₂, a₃, a₄]

/-! ### A point strictly inside a rectangle, right of the cut -/

section Point

variable (J S X U r : PTm n)

/-- The two readings of the numerator of the real part agree. -/
theorem root_real_numerator : Γ ⊢[PRAAx] rootAbscissa J r ≐ realNumerator (anchor J) r :=
  congrMonus (add_comm _ _) (.eqRefl _)

/-- `|Im s| ≤ J + 1` for a point strictly inside a rectangle of height `U/S ≤ J + 1`. -/
theorem interior_imag (hS : Γ ⊢[PRAAx] le one S) (hU : Γ ⊢[PRAAx] le U (S*succ J))
    (hi : Γ ⊢[PRAAx] strictInterior J S X U r) :
    Γ ⊢[PRAAx] le (ad (imagPositive r) (imagNegative r)) (succ J*rawDen r) := by
  let d := rawDen r
  let p := imagPositive r
  let m := imagNegative r
  let H := succ J
  have scaleCap : Γ ⊢[PRAAx] le (U*d) (S*(H*d)) :=
    le_congr (.eqRefl _) (mul_assoc S H d) (mul_le_mul_right d hU)
  have ib : Γ ⊢[PRAAx] le m (p+H*d) := by
    apply mul_le_cancel_at (Common.pos_of_one_le hS)
    exact le_trans (le_of_lt hi.andE₂.andE₂.andE₁)
      (le_congr (.eqRefl _) (by ipra_ring) (add_le_add_right (S*p) scaleCap))
  have ia : Γ ⊢[PRAAx] le p (m+H*d) := by
    apply mul_le_cancel_at (Common.pos_of_one_le hS)
    exact le_trans (le_of_lt hi.andE₂.andE₂.andE₂)
      (le_congr (.eqRefl _) (by ipra_ring) (add_le_add_right (S*m) scaleCap))
  exact ad_le_of ia ib

/-- **`|r| ≤ A − 1/4`** for a point strictly inside the rectangle with `Re s ≥ 1/2`. -/
theorem interior_radius (hS : Γ ⊢[PRAAx] le one S) (hU : Γ ⊢[PRAAx] le U (S*succ J))
    (hi : Γ ⊢[PRAAx] strictInterior J S X U r)
    (half : Γ ⊢[PRAAx] le (rawDen r) (two*rootAbscissa J r)) :
    Γ ⊢[PRAAx] bounded r (monus (num 4*anchor J) one) (num 4) := by
  let A := anchor J
  let d := rawDen r
  let x := rootAbscissa J r
  let P := (re (rawGaussian r)).pos
  let N := (re (rawGaussian r)).neg
  let p := imagPositive r
  let m := imagNegative r
  let R := monus (num 4*A) one
  let c := monus (A*d) x
  have hd := raw_den_positive (Γ := Γ) r
  have hA := anchor_positive (Γ := Γ) J
  have big := QuarticTaylorBudgets.anchor_at_least_1024 (Γ := Γ) J
  have coords := interior_coordinates J S X U r hS hi
  have order : Γ ⊢[PRAAx] le (realNegative r) (realPositive J r) :=
    mul_le_cancel_at (Common.pos_of_one_le hS) (le_trans (le_add_left _ _) (le_of_lt hi.andE₁))
  have e : Γ ⊢[PRAAx] P+A*d ≐ N+x := eq_add_of_le order
  have right : Γ ⊢[PRAAx] le x (two*d) := le_of_lt coords.andE₂.andE₁
  have bigd : Γ ⊢[PRAAx] le (num 1024*d) (A*d) := mul_le_mul_right d big
  have xA : Γ ⊢[PRAAx] le x (A*d) := by ipra_le! with [right, bigd]
  have ec : Γ ⊢[PRAAx] A*d ≐ x+c := eq_add_of_le xA
  have hadR : Γ ⊢[PRAAx] le (ad P N) c :=
    ad_le_of (by ipra_le! with [e, ec]) (by ipra_le! with [e, ec])
  have h4 : Γ ⊢[PRAAx] le one (num 4*A) :=
    Common.one_le_mul _ _ (Common.one_le_succ (num 3)) hA
  have er : Γ ⊢[PRAAx] num 4*A ≐ one+R := eq_add_of_le h4
  have erd : Γ ⊢[PRAAx] (num 4*A)*d ≐ (one+R)*d := congrMul er (.eqRefl d)
  have h₁ : Γ ⊢[PRAAx] le (num 4*ad P N+d) (R*d) := by ipra_le! with [hadR, ec, half, erd]
  have hI := interior_imag J S X U r hS hU hi
  have fit := norm_fit (num 4*ad P N) d R (ad p m) (succ J) h₁ hI (anchor_room J)
  exact bounded_of_cleared r (rawGaussian r) d R (num 4) hd (Common.one_le_succ (num 3))
    (raw_represents r)
    (le_congr (by ipra_ring : Γ ⊢[PRAAx] (num 4*ad P N)*(num 4*ad P N)+num 16*(ad p m*ad p m) ≐
      (num 4*num 4)*(ad P N*ad P N+ad p m*ad p m)) (.eqRefl _) fit)

/-- **`|s| ≤ A`** for a point strictly inside the rectangle: `bounded ((s − 1) + 1) A 1`. -/
theorem interior_coordinate (hS : Γ ⊢[PRAAx] le one S) (hU : Γ ⊢[PRAAx] le U (S*succ J))
    (hc : Γ ⊢[PRAAx] canonical r) (hi : Γ ⊢[PRAAx] strictInterior J S X U r)
    (hrad : Γ ⊢[PRAAx] bounded r (monus (num 4*anchor J) one) (num 4)) :
    Γ ⊢[PRAAx] bounded (qadd (regularizingFactor (anchor J) r) qone) (anchor J) one := by
  let A := anchor J
  let E := rawDen r
  let a := realNumerator A r
  let tp := imaginaryPositive r
  let tn := imaginaryNegative r
  let V := radiusNumerator a
  let W := ComplexPhase.numerator tp tn
  have hA := anchor_positive (Γ := Γ) J
  have hE := raw_den_positive (Γ := Γ) r
  have read := read_from_radius A r hA hc (sixteenth_radius J r hrad)
  have eq := chart_coordinate A a E tp tn E r hA read.andE₂.andE₂.eqSymm
  have hC := qadd_represents (weightCoordinate a E) (ordinate tp tn E) V W E hE
    (radius_represents a E hE) (ofGaussian_represents W E hE)
  have eN : Γ ⊢[PRAAx] normSq (ComplexLogarithmRemainder.add V W) ≐ a*a+ad tp tn*ad tp tn := by
    apply deriveNat
    have s := sq_nat (Γ := Γ) (⟨tp, tn⟩ : ZT n)
    rw [ZT.toZ_sq] at s
    ipra_simps
    rw [normSq_eval (Γ := Γ) (ComplexLogarithmRemainder.add V W)]
    simp only [re_add, im_add]
    dsimp only [V, W, radiusNumerator, ComplexPhase.numerator]
    rw [eval_re_code, eval_re_code, eval_im_code, eval_im_code]
    simp only [ZT.toZ, ZT.ofNat] at s ⊢
    ipra_simps
    linear_combination s
  have coords := interior_coordinates J S X U r hS hi
  have ha : Γ ⊢[PRAAx] le a (two*E) :=
    le_congr (root_real_numerator J r) (.eqRefl _) (le_of_lt coords.andE₂.andE₁)
  have hI : Γ ⊢[PRAAx] le (ad tp tn) (succ J*E) := interior_imag J S X U r hS hU hi
  have sq₁ := Common.mul_le_mul ha ha
  have sq₂ := Common.mul_le_mul hI hI
  have room := mul_le_mul_right (E*E) (anchor_square_room (Γ := Γ) J)
  have cleared : Γ ⊢[PRAAx] le ((one*one)*normSq (ComplexLogarithmRemainder.add V W))
      ((A*A)*(E*E)) :=
    le_congr (congrMul (.eqRefl _) eN).eqSymm (.eqRefl _) (by ipra_le! with [sq₁, sq₂, room])
  exact bound_congr eq.eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_of_cleared _ _ E A one hE (le_refl one) hC cleared)

/-- **The three bounds of `StageClosenessPoint.point_closeness_succ`** at a canonical point
strictly inside a rectangle of height at most `J + 1`, to the right of the cut. -/
theorem interior_point_guards (T : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hU : Γ ⊢[PRAAx] le U (S*succ J))
    (hc : Γ ⊢[PRAAx] canonical r) (hi : Γ ⊢[PRAAx] strictInterior J S X U r)
    (cut : Γ ⊢[PRAAx] lt ((num 8*T+one)*rawDen r) ((num 16*T)*rootAbscissa J r)) :
    Γ ⊢[PRAAx] bounded r (monus (num 4*anchor J) one) (num 4) ⋏
      (le (rawDen r) (two*realNumerator (anchor J) r) ⋏
        bounded (qadd (regularizingFactor (anchor J) r) qone) (anchor J) one) := by
  have half := half_of_cut T (rawDen r) (rootAbscissa J r) cut
  have hrad := interior_radius J S X U r hS hU hi half
  exact .andI hrad (.andI
    (le_congr (.eqRefl _) (congrMul (.eqRefl two) (root_real_numerator J r)) half)
    (interior_coordinate J S X U r hS hU hc hi hrad))

end Point

/-! ### The crossed root -/

ipra_subst PrincipalTaylorOuterAgreement.prefixCost [PTm.subst_num, two]
ipra_subst PrincipalTaylorOuterAgreement.comparisonCost [subst_prefixCost,
  PrincipalTaylorCommonCutoff.subst_cutoffCost, PrincipalTaylorCommonClock.subst_retimingCost]
ipra_subst stageCost [subst_comparisonCost, PrincipalRegularizedCofinalTail.subst_cost,
  QuarticTaylorCoefficientProgram.subst_anchor, PTm.subst_num, two]

/-- **Closeness of the two tables at a crossed root right of the cut**, for every stage `k'` not
below the pinned stage `k`: `|T_{k'+1}(r) − T_{k+1}(r)| ≤ 2·stageCost q J / 2^(k+1)`. -/
theorem tables_close_at_root (n₀ y q k' : PTm n)
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀) (hq : Γ ⊢[PRAAx] le one q)
    (hk : Γ ⊢[PRAAx] le (pinnedStage n₀ y q) k') :
    TablesClose Γ n₀ y q k' (two*stageCost q (reportJT q y))
      (unit (succ (pinnedStage n₀ y q))) := by
  have g := context_guards n₀ y q hn₀ hq
  have pos := crossed_root_position n₀ y q hn₀ hq
  have guards := interior_point_guards (Syn.shift (reportJT q y)) (Syn.shift (rectS n₀ y q))
    (Syn.shift (rectX n₀ y q)) (Syn.shift (rectU n₀ y q))
    (entry (Syn.shift (roots n₀ y q)) (var 0)) (Syn.shift (reportLT n₀))
    g.andE₂.andE₂.andE₁ g.andE₂.andE₂.andE₂.andE₂ pos.andE₁ (root_interior n₀ y q hn₀ hq) Prf.hyp0
  have hk' : rootContext Γ n₀ y q ⊢[PRAAx]
      le (reportSplitStage (Syn.shift q) (Syn.shift (reportJT q y)) (Syn.shift (reportLT n₀)))
        (Syn.shift k') := by
    have h : rootContext Γ n₀ y q ⊢[PRAAx] (le (pinnedStage n₀ y q) k').shift :=
      (Prf.shift hk).wk.wk.wk
    simpa only [Fm.shift, Syn.shift, subst_le, pinnedStage, subst_reportSplitStage] using h
  have close := point_closeness_succ (Syn.shift q) (Syn.shift (reportJT q y))
    (entry (Syn.shift (roots n₀ y q)) (var 0))
    (reportSplitStage (Syn.shift q) (Syn.shift (reportJT q y)) (Syn.shift (reportLT n₀)))
    (Syn.shift k') g.andE₁ pos.andE₁ guards.andE₁ guards.andE₂.andE₁ guards.andE₂.andE₂ hk'
  unfold TablesClose
  simpa only [Syn.shift, PTm.subst_mul, subst_stageCost, subst_unit, PTm.subst_succ,
    PTm.subst_zero, pinnedStage, subst_reportSplitStage, two, one] using close

#print axioms half_of_cut
#print axioms interior_radius
#print axioms interior_coordinate
#print axioms interior_point_guards
#print axioms tables_close_at_root

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CutTransferCloseRoot
