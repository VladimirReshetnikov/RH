import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Reports.GeneratedChangedLevelMargin
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Reports.ChangedLevelInflatedGridMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedCharacterPerronAggregate
import IPRADerivations.Foundations.FiniteHausdorff

/-! # The least retained squared norm on the report's counted grid -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportVertexMinimum

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GeneratedExponentTables (count block)
open GeneratedVertexNormSamples (samples vertexSamples)
open PrincipalRightGridFormula (denominatorT firstT samplingPrecisionT)
open RightGridVertexMargin (liftGrid activeVertexContext)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalIntegerNormalization (normalize)
open OneSidedReportScaleTerms (reportJT reportLT)
open CountedGridResolutionTerm (resolutionT)
open RetainedCharacterPerronAggregate (reportOrdinalsAccepted)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The stored principal slot has index zero. The score for ordinal `i`
reads the following slot of the generated array. -/
def slotBody : PTm 2 := entry (var 1) (succ (var 0))
def slotScore : PR 2 := PTm.toPR slotBody

private theorem score_at (i R : PTm n) :
    Γ ⊢[PRAAx] RationalArgmin.value slotScore i R ≐ entry R (succ i) := by
  simpa only [RationalArgmin.value,slotScore,ap2,slotBody, Syn.subst_var, subst_entry, ConciseIPRA.PTm.subst_succ,
    Matrix.cons_val_zero, Matrix.cons_val_one] using (toPR_eq (Γ := Γ) slotBody ![i,R])

/-- Least nonprincipal sample over the `c` live ordinals. Its value
is used only when at least one ordinal exists. -/
def minimum (c R : PTm n) : PTm n :=
  entry R (succ (RationalArgmin.selected slotScore (pred c) R))

ipra_subst minimum [subst_entry,RationalArgmin.subst_selected]

theorem minimum_le_slot (c R i : PTm n) (hi : Γ ⊢[PRAAx] lt i c) :
    Γ ⊢[PRAAx] rationalLE (minimum c R) (entry R (succ i)) :=
  rationalLE_congr (score_at _ _) (score_at _ _)
    (RationalArgmin.selected_minimal slotScore (pred c) i R (Foundations.FiniteHausdorff.index_le_pred hi))

/-- A floor on the computed minimum is equivalent to the bounded
universal comparison, including for an empty retained block. -/
theorem minimum_floor_iff (c R b : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (lt zero c ⟶ rationalLE b (minimum c R))
      (.all (lt (var 0) (Syn.shift c) ⟶
        rationalLE (Syn.shift b) (entry (Syn.shift R) (succ (var 0))))) := by
  refine .andI (.impI (.allI (.impI ?_))) (.impI (.impI ?_))
  · let Δ := lt (var 0) (Syn.shift c) :: ((lt zero c ⟶ rationalLE b (minimum c R)) :: Γ).map Fm.shift
    have hi : Δ ⊢[PRAAx] lt (var 0) (Syn.shift c) := Prf.hyp0
    have floor : Δ ⊢[PRAAx] lt zero (Syn.shift c) ⟶ rationalLE (Syn.shift b) (minimum (Syn.shift c) (Syn.shift R)) := by
      have e : (lt zero c ⟶ rationalLE b (minimum c R)).shift =
          (lt zero (Syn.shift c) ⟶ rationalLE (Syn.shift b) (minimum (Syn.shift c) (Syn.shift R))) := by
        simp only [Fm.shift,Fm.subst_imp,Syn.shift,subst_lt,PTm.subst_zero,RationalArgmin.subst_rationalLE,subst_minimum]
      exact e ▸ (Prf.hyp1 : Δ ⊢[PRAAx] (lt zero c ⟶ rationalLE b (minimum c R)).shift)
    exact RationalArgmin.transitive (floor.impE (lt_of_le_of_lt (zero_le _) hi)) (minimum_le_slot _ _ _ hi)
  · let i := RationalArgmin.selected slotScore (pred c) R
    let slots := Fm.all (lt (var 0) (Syn.shift c) ⟶
      rationalLE (Syn.shift b) (entry (Syn.shift R) (succ (var 0))))
    let Δ := lt zero c :: slots :: Γ
    have hi : Δ ⊢[PRAAx] lt i c := Foundations.FiniteHausdorff.index_lt Prf.hyp0
      (RationalArgmin.selected_spec slotScore (pred c) R)
    have read := Prf.allE i (Prf.hyp1 : Δ ⊢[PRAAx] slots)
    simp only [Fm.subst_imp,subst_lt,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift,
      RationalArgmin.subst_rationalLE,subst_entry,PTm.subst_succ] at read
    exact read.impE hi

/-- The exact threshold for the least nonprincipal slot at one vertex.
The empty retained block imposes no comparison. -/
def minimumAt (q J D S H i j : PTm n) : Fm PTm n :=
  lt zero (count q) ⟶ rationalLE (normalize (ZT.ofNat one) (D*D))
    (minimum (count q) (vertexSamples q J (samplingPrecisionT D) S H i j))

ipra_subst minimumAt [GeneratedExponentTables.subst_count, RationalArgmin.subst_rationalLE,
  RationalIntegerNormalization.subst_normalize, ZT.subst, ZT.ofNat, vertexSamples,
  GeneratedVertexNormSamples.subst_samples, ChangedLevelGridMesh.subst_centeredVertex,
  ChangedLevelInflatedGridMargin.subst_samplingPrecisionT]

/-- All active vertices of the original mesh, with one computed minimum
per vertex independent of the retained ordinal. -/
def gridMinimum (q J L H D : PTm n) : Fm PTm n :=
  let S := denominatorT q L H D
  .all (.all (lt (var 1) (liftGrid (succ (num 4*S))) ⟶
    lt (var 0) (liftGrid (succ (two*H*S))) ⟶ le (liftGrid (firstT q L H D)) (var 1) ⟶
    minimumAt (liftGrid q) (liftGrid J) (liftGrid D) (liftGrid S) (liftGrid H) (var 1) (var 0)))

ipra_subst gridMinimum [liftGrid, PrincipalRightGridFormula.subst_denominatorT,
  PrincipalRightGridFormula.subst_firstT, Foundations.BoundedFormulas.subst_up_shift',
  Syn.up_one, Syn.up_zero]

theorem packet_accepts_of_minimum (q J L H D r : PTm n)
    (hr : Γ ⊢[PRAAx] lt r (count q)) (hg : Γ ⊢[PRAAx] gridMinimum q J L H D) :
    let p := entry (block q) r
    Γ ⊢[PRAAx] RightGridAcceptance.nonprincipalBit (sndT p) q (fstT p) J L H D ≐ one := by
  apply GeneratedChangedLevelMargin.packet_accepts_of_stored_threshold q J L H D r hr
  let Δ := activeVertexContext q L H D Γ
  have hr' : Δ ⊢[PRAAx] lt (liftGrid r) (count (liftGrid q)) := by
    simpa only [liftGrid,Syn.shift,GeneratedExponentTables.subst_count] using
      (Order.shift_lt (Order.shift_lt hr)).wk.wk.wk
  unfold gridMinimum at hg
  have vertex := (((hg.allOpen.allOpen.wk.wk.wk.impE hyp2).impE Prf.hyp1).impE Prf.hyp0)
  have live : Δ ⊢[PRAAx] lt zero (count (liftGrid q)) := lt_of_le_of_lt (zero_le _) hr'
  exact RationalArgmin.transitive (vertex.impE live) (minimum_le_slot _ _ _ hr')

/-- The counted mesh minimum supplies every nonprincipal report bit at the
actual cutoff and modulus. -/
theorem reportOrdinalsAccepted_of_minimum (N y q : PTm n)
    (hg : let J := reportJT q y
          let L := reportLT N
          let H := J+num 8
          Γ ⊢[PRAAx] gridMinimum q J L H (resolutionT q L H)) :
    Γ ⊢[PRAAx] reportOrdinalsAccepted N y q := by
  refine .allI (.impI ?_)
  let q' := Syn.shift q
  let Δ := lt (var 0) (count q') :: Γ.map Fm.shift
  let J := reportJT q' (Syn.shift y)
  let L := reportLT (Syn.shift N)
  let H := J+num 8
  have grid : Δ ⊢[PRAAx] gridMinimum q' J L H (resolutionT q' L H) := by
    simpa only [q',J,L,H,Fm.shift,Syn.shift,subst_gridMinimum,
      OneSidedReportScaleTerms.subst_reportJT,OneSidedReportScaleTerms.subst_reportLT,
      PrincipalTaylorPrescribedAcceptance.subst_resolutionT,PTm.subst_add,PTm.subst_num] using hg.shift.wk
  exact packet_accepts_of_minimum q' J L H _ (var 0) Prf.hyp0 grid

/-- On the original modulus no change of level or change of sample is
needed. The count of the remaining factors determines how much of the
generated product's lower bound can be assigned to its least retained slot. -/
theorem minimumAt_of_product (q J D S H i j A B P T : PTm n)
    (hD : Γ ⊢[PRAAx] le one D)
    (hpay : Γ ⊢[PRAAx] le (ChangedLevelStoredMargin.denominator q B P)
      ((D*D)*ChangedLevelStoredMargin.numerator q (two*A) T))
    (hprod : Γ ⊢[PRAAx] ChangedLevelStoredMargin.productInputAt q J (samplingPrecisionT D)
      (QuadraticRightBoxGrid.centeredVertex J S H i j) A B P T) :
    Γ ⊢[PRAAx] minimumAt q J D S H i j := by
  let k := samplingPrecisionT D
  let w := QuadraticRightBoxGrid.centeredVertex J S H i j
  let R := samples q J k w
  let r := RationalArgmin.selected slotScore (pred (count q)) R
  let Δ := lt zero (count q) :: Γ
  refine .impI ?_
  have hr : Δ ⊢[PRAAx] lt r (count q) :=
    Foundations.FiniteHausdorff.index_lt Prf.hyp0 (RationalArgmin.selected_spec _ _ _)
  have hs := GeneratedVertexRatioMargin.vertex_packet_live q J k S H i j r hr
  have input : Δ ⊢[PRAAx] ChangedLevelStoredMargin.productInputAt q J k w A B P T := hprod.wk
  have hB := input.andE₁.andE₂.andE₁
  have hP := input.andE₁.andE₂.andE₂.andE₁
  have hm := GeneratedVertexRatioMargin.selected_stored_margin q J k w (succ r) (two*A) B P T
    hs hB hP input.andE₁.andE₂.andE₂.andE₂ input.andE₂.andE₁ input.andE₂.andE₂
  refine GeneratedChangedLevelMargin.threshold_of_margin _ _ _ D ?_ hD.wk hm ?_
  · exact GaussianRationalHorner.positive_product _ _
      (GaussianRationalHorner.positive_product _ _ hB hB) (pw_one_le hP _)
  · exact le_congr (ChangedLevelStoredMargin.denominator_at q J k w B P).eqSymm
      (congrMul (.eqRefl _) (ChangedLevelStoredMargin.numerator_at q J k w (two*A) T).eqSymm) hpay.wk

/-- The common product margin and cap on the actual mesh give its
nonprincipal minimum everywhere. The only payment is for the other stored
factors at this same precision. -/
theorem gridMinimum_of_product (q J L H D A B P T : PTm n)
    (hD : Γ ⊢[PRAAx] le one D)
    (hpay : Γ ⊢[PRAAx] le (ChangedLevelStoredMargin.denominator q B P)
      ((D*D)*ChangedLevelStoredMargin.numerator q (two*A) T))
    (hg : Γ ⊢[PRAAx] ChangedLevelInflatedGridMargin.gridInput q J L H D A B P T) :
    Γ ⊢[PRAAx] gridMinimum q J L H D := by
  refine .allI (.allI (.impI (.impI (.impI ?_))))
  let Δ := activeVertexContext q L H D Γ
  let S := denominatorT q L H D
  have upSucc (a : PTm n) : liftGrid (succ a) = succ (liftGrid a) := by
    simp only [liftGrid,Syn.shift,PTm.subst_succ]
  have col : Δ ⊢[PRAAx] lt (var 1) (succ (liftGrid (num 4*S))) := by
    rw [← upSucc]
    exact hyp2
  have row : Δ ⊢[PRAAx] lt (var 0) (succ (liftGrid (two*H*S))) := by
    rw [← upSucc]
    exact Prf.hyp1
  have top : Δ ⊢[PRAAx] le (var 0) (liftGrid (two*(S*H))) := by
    apply le_congr (.eqRefl _) _ (Order.le_of_lt_succ row)
    simp only [liftGrid,Syn.shift,PTm.subst_mul]
    ipra_ring
  have left : Δ ⊢[PRAAx] le (liftGrid (firstT q L H D)) (var 1) := Prf.hyp0
  have input := (((hg.allOpen.allOpen.wk.wk.wk.impE left).impE
    (Order.le_of_lt_succ col)).impE top)
  rw [RightGridVertexMargin.lift_sampling_precision] at input
  have payment : Δ ⊢[PRAAx] le (ChangedLevelStoredMargin.denominator (liftGrid q) (liftGrid B) (liftGrid P))
      ((liftGrid D*liftGrid D)*ChangedLevelStoredMargin.numerator (liftGrid q) (two*liftGrid A) (liftGrid T)) := by
    simpa only [ChangedLevelStoredMargin.denominator,ChangedLevelStoredMargin.numerator,liftGrid,Syn.shift,
      PTm.subst_mul,PTm.subst_succ,PTm.subst_zero,GeneratedExponentTables.subst_count,pw,subst_ap2] using
      (Order.shift_le (Order.shift_le hpay)).wk.wk.wk
  exact minimumAt_of_product _ _ _ _ _ _ _ _ _ _ _
    (Order.shift_one_le (Order.shift_one_le hD)).wk.wk.wk payment input

/-- One product-grid certificate at the literal counted resolution pays the
whole retained-ordinal scan. No common multiple or larger auxiliary
precision is used. -/
theorem reportOrdinalsAccepted_of_product (N y q A B P T : PTm n)
    (hpay : let J := reportJT q y
            let D := resolutionT q (reportLT N) (J+num 8)
            Γ ⊢[PRAAx] le (ChangedLevelStoredMargin.denominator q B P)
              ((D*D)*ChangedLevelStoredMargin.numerator q (two*A) T))
    (hg : let J := reportJT q y
          let L := reportLT N
          let H := J+num 8
          Γ ⊢[PRAAx] ChangedLevelInflatedGridMargin.gridInput q J L H (resolutionT q L H) A B P T) :
    Γ ⊢[PRAAx] reportOrdinalsAccepted N y q :=
  reportOrdinalsAccepted_of_minimum N y q
    (gridMinimum_of_product _ _ _ _ _ _ _ _ _ (pw_one_le (Common.one_le_succ _) _) hpay hg)

/-- Closed iPRA implication on arbitrary report inputs and rational
parameters for the generated product. -/
theorem reportOrdinalsAccepted_of_product_closed :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 7
      (let N := var 0
       let y := var 1
       let q := var 2
       let A := var 3
       let B := var 4
       let P := var 5
       let T := var 6
       let J := reportJT q y
       let L := reportLT N
       let H := J+num 8
       let D := resolutionT q L H
       le (ChangedLevelStoredMargin.denominator q B P) ((D*D)*ChangedLevelStoredMargin.numerator q (two*A) T) ⟶
       ChangedLevelInflatedGridMargin.gridInput q J L H D A B P T ⟶ reportOrdinalsAccepted N y q) :=
  closeUniv 7 (.impI (.impI (reportOrdinalsAccepted_of_product _ _ _ _ _ _ _ Prf.hyp1 Prf.hyp0)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportVertexMinimum
