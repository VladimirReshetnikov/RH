import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftAssignedChargeMass
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftExactLogRemainder
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftCommonCharge

/-! Use the original 850-unit exterior charge on every sampled row of
the original signed left edge. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftExteriorFold850

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open RetainedLeftAssignedChargeMass (assignedCharge subst_chargeData chargeData chargeRow charge_row_at)
open RetainedLeftCommonCharge (chargeBody chargeDenominator chargeNumerator charge_body_at subst_chargeNumerator)
open RetainedLeftComputedBinMask (radiusTable subst_radiusTable)
open RetainedLeftBinDiskCount (binCount subst_binCount)
open RetainedLeftBinMask (mask dataTable subst_dataTable)
open RetainedLeftExactLogRemainder (exterior_row_bound_850)
open RetainedLeftExteriorFoldBudget (assignedBinIndex binCap subst_binCap signedBinCaps subst_signedBinCaps
  bin_cap_at assigned_exterior_row_of_side actual_exterior_fold_of_row)
open RetainedLeftMaskedPoleFold (exteriorFold signedWeightBounds)
open RetainedLeftWeightedLocalRows (assignedBinWeight)
open RetainedLeftWeightedScore (binCaps)
open RetainedLeftContourFold (queryRows weightRows)
open RetainedRectangleRootSelection (meshDenominator leftNumerator heightNumerator)
open RetainedLeftReportCostAggregation (subst_heightNumerator)
open RetainedSelectedMeshSchedule (reportHeightDivisions)
open RetainedHorizontalCostSample (subst_reportHeightDivisions)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def computedBinTable (J R : PTm n) (top : Bool) : PTm n := dataTable J R (radiusTable J R top) top
ipra_subst computedBinTable [subst_dataTable,subst_radiusTable]

def countCap (q J R t : PTm n) (top : Bool) : Fm PTm n :=
  le (num 16*binCount mask R (entry (computedBinTable J R top) t)) (num 45*chargeNumerator q t)
ipra_subst countCap [subst_computedBinTable,subst_binCount,subst_entry,subst_chargeNumerator,PTm.subst_num]

def signedCountCaps (q J R : PTm n) : Fm PTm n :=
  .all (lt (var 0) (succ (Syn.shift J)) ⟶
    (countCap (Syn.shift q) (Syn.shift J) (Syn.shift R) (var 0) false ⋏
      countCap (Syn.shift q) (Syn.shift J) (Syn.shift R) (var 0) true))
ipra_subst signedCountCaps [subst_countCap,Syn.subst_shift,Syn.shift_subst]

/-- The same computed count certificates already used to choose the
passing mark supply the exterior count bounds. -/
theorem signed_count_caps_of_report (q J R : PTm n)
    (lo : Γ ⊢[PRAAx] binCaps mask chargeBody J R chargeDenominator q (computedBinTable J R false))
    (hi : Γ ⊢[PRAAx] binCaps mask chargeBody J R chargeDenominator q (computedBinTable J R true)) :
    Γ ⊢[PRAAx] signedCountCaps q J R := by
  refine .allI (.impI ?_)
  let sh (x : PTm n) := Syn.shift x
  let j : PTm (n+1) := var 0
  let Δ := lt j (succ (sh J)) :: Γ.map Fm.shift
  have live : Δ ⊢[PRAAx] lt j (succ (sh J)) := .hyp0
  have read (top : Bool)
      (h : Γ ⊢[PRAAx] binCaps mask chargeBody J R chargeDenominator q (computedBinTable J R top)) :
      Δ ⊢[PRAAx] countCap (sh q) (sh J) (sh R) j top := by
    have term : Δ ⊢[PRAAx] le (num 16*binCount mask (sh R) (entry (computedBinTable (sh J) (sh R) top) j))
        (num 45*inst2 chargeBody j (sh q)) := by
      simpa only [Δ,sh,j,Syn.shift,chargeDenominator,PTm.subst_num,subst_computedBinTable,binCount] using
        (h.allOpen.wk.impE live).andE₂
    exact le_congr (.eqRefl _) (congrMul (.eqRefl _) (charge_body_at (sh q) j)) term
  exact .andI (read false lo) (read true hi)

private theorem count_cap_at (q J R t : PTm n) (top : Bool)
    (h : Γ ⊢[PRAAx] signedCountCaps q J R) (ht : Γ ⊢[PRAAx] lt t (succ J)) :
    Γ ⊢[PRAAx] countCap q J R t top := by
  have e : Γ ⊢[PRAAx] lt t (succ J) ⟶ (countCap q J R t false ⋏ countCap q J R t true) := by
    simpa only [signedCountCaps,Fm.subst_imp,Fm.subst_and,subst_lt,PTm.subst_succ,subst_countCap,
      Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using h.allE t
  cases top
  · exact (e.impE ht).andE₁
  · exact (e.impE ht).andE₂

/-- Sum exactly the original sampled exterior fold against the computed
natural cost for each literal signed row, using the common kernel units. -/
theorem actual_exterior_fold_850 (p y h q J H R N a b A C E : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hN : Γ ⊢[PRAAx] le one N) (ha : Γ ⊢[PRAAx] le a N)
    (hb : Γ ⊢[PRAAx] le b (reportHeightDivisions R))
    (hq : Γ ⊢[PRAAx] le one q) (hE : Γ ⊢[PRAAx] le one E)
    (caps : Γ ⊢[PRAAx] signedBinCaps q J R) (counts : Γ ⊢[PRAAx] signedCountCaps q J R)
    (weights : let Q := reportHeightDivisions R
      let U := A*heightNumerator J N Q b
      let T := weightRows p y h (A*meshDenominator N Q) (A*leftNumerator N Q a) U
      Γ ⊢[PRAAx] signedWeightBounds J H R (A*(num 8*N)) U T C E) :
    let Q := reportHeightDivisions R
    let F := A*(num 8*N)
    let S := A*meshDenominator N Q
    let L := A*leftNumerator N Q a
    let U := A*heightNumerator J N Q b
    let lo := dataTable J R (radiusTable J R false) false
    let hi := dataTable J R (radiusTable J R true) true
    let V := queryRows J S L U
    let T := weightRows p y h S L U
    Γ ⊢[PRAAx] bounded (exteriorFold mask R V T F U lo hi)
      ((num 850*C)*ap2 (sumF (chargeRow chargeBody)) (two*U) (chargeData J H R F U q)) (num 16*E) := by
  intro Q F S L U lo hi V T
  refine actual_exterior_fold_of_row (chargeRow chargeBody) p y h J H R N a b A C E
    (chargeData J H R F U q) (num 850*C) (num 16*E) hb
    (positive_product _ _ (Common.one_le_succ (num 15)) hE) weights ?_
  intro sh j Δ Q' F' S' L' U' lo' hi' V' T' hb' hj weight
  have hc : Δ ⊢[PRAAx] signedBinCaps (sh q) (sh J) (sh R) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_signedBinCaps] using caps.shift.wk
  have hcount : Δ ⊢[PRAAx] signedCountCaps (sh q) (sh J) (sh R) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_signedCountCaps] using counts.shift.wk
  have row := assigned_exterior_row_of_side (sh p) (sh y) (sh h) (sh J) (sh R) (sh N) (sh a) (sh b) (sh A) j
    ((num 850*sh C)*assignedCharge chargeBody (sh J) (sh H) (sh R) F' U' (sh q) j) (num 16*sh E)
    (Order.shift_one_le hA).wk (Order.shift_one_le hN).wk (Order.shift_le ha).wk hb' hj ?_
  · have read := charge_row_at (Γ := Δ) chargeBody (sh J) (sh H) (sh R) F' U' (sh q) j
    simpa only [sh,Syn.shift,F,F',S',L',U,U',Q,Q',lo',hi',V',T',subst_chargeData,subst_heightNumerator,
      subst_reportHeightDivisions,PTm.subst_mul,PTm.subst_num] using
      bound_congr (.eqRefl _) (congrMul (.eqRefl _) read.eqSymm) (.eqRefl _) row
  · intro ψ top t c m d Λ live pos k dataRead _
    let W := assignedBinWeight (sh J) (sh H) (sh R) F' U' j
    have cap := bin_cap_at (sh q) (sh J) (sh R) t top hc.wk live
    have cnt := count_cap_at (sh q) (sh J) (sh R) t top hcount.wk live
    have fit : Λ ⊢[PRAAx] le (num 16*binCount mask (sh R) m) (num 45*chargeNumerator (sh q) t) :=
      le_congr (congrMul (.eqRefl _) (congrAp2 (sumF mask) (.eqRefl _) dataRead)) (.eqRefl _) cnt
    have pay := exterior_row_bound_850 (sh q) t c (sh R) V' T' j (sh C*W) (sh E)
      (Order.shift_one_le hq).wk.wk (Order.shift_one_le hE).wk.wk pos weight.wk cap fit
    have charge : Λ ⊢[PRAAx] inst2 chargeBody (assignedBinIndex (sh R) F' U' j) (sh q) ≐ chargeNumerator (sh q) t :=
      (congrInst2 chargeBody k (.eqRefl _)).eqTrans (charge_body_at (sh q) t)
    have cross : Λ ⊢[PRAAx] (sh C*W)*(num 850*chargeNumerator (sh q) t) ≐ (num 850*sh C)*(W*chargeNumerator (sh q) t) := by
      ipra_ring
    have radius := cross.eqTrans (congrMul (.eqRefl _) (congrMul (.eqRefl _) charge.eqSymm))
    exact bound_congr (.eqRefl _) radius (.eqRefl _) pay

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftExteriorFold850
