import IPRADerivations.Foundations.TwoValueSum
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ClassOneCount
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainDirectionCount
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeSelector

/-! # Exact degree and column count from the two residue counts

The class of one contributes a long order at each of its unit
labels. The selected labels carry weight b and every other label
carries the far weight. These contributions use all the columns,
independently of which singletons were marked for the fee. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations (sum_by_bit)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.SequenceEvaluation (applyEntry apply_entry_at)
open PrimeRemainderPlaceWeights (offWeight subst_offWeight weight_selected weight_unselected)
open ReducedResidues (labels subst_labels label_bit sum_labels)
open ResidueMasks (unitMask classOneMask)
open TerminalNullChoice.Stage (boxOffset columnOffset)
open Totient (phi)

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem residue_cells (D q places x N b i : PTm k) (hi : Γ ⊢[PRAAx] lt i (phi D)) :
    let A := residueOrders D q x b
    let W := residueWeights D places x N b
    let c := inst2 (applyEntry ClassOneCount.body) i (pairT (labels D) (pairT q D))
    let r := inst2 (applyEntry TerminalGainDirectionCount.body) i (pairT (labels D) (pairT places D))
    let v := inst2 columnRow i (pairT W zero)
    Γ ⊢[PRAAx] (entry A i ≐ c*(x*b)) ⋏
      (((r ≐ zero) ⋏ v ≐ offWeight x N b) ⋎ ((r ≐ one) ⋏ v ≐ b)) := by
  intro A W c r v
  have reads := actual_weights (Γ := Γ) D q places x N b
  have row : Γ ⊢[PRAAx] weightAt A W (labels D) q places x N b i := by
    ipra_elim reads at i with [hi] using [weightRows,subst_weightAt]
  have live : Γ ⊢[PRAAx] unitMask D (entry (labels D) i) ≐ one := label_bit D i hi
  have order : Γ ⊢[PRAAx] c ≐ classOneMask q (entry (labels D) i) := by
    unfold c
    ipra_rw [apply_entry_at,ClassOneCount.body_at,live,one_mul]
  let t := TerminalOriginalPrimeGain.selected places (entry (labels D) i)
  have mark : Γ ⊢[PRAAx] r ≐ t := by
    unfold r
    ipra_rw [apply_entry_at,TerminalGainDirectionCount.body_at,live,one_mul]
  have value := (column_row_at W zero i).eqTrans ((add_zero _).eqTrans row.andE₂)
  refine .andI (row.andE₁.eqTrans (congrMul order.eqSymm (.eqRefl _))) ?_
  have bit : Γ ⊢[PRAAx] t ≐ zero ⋎ t ≐ one := Common.sg_zero_or_one _
  ipra_rcases bit as off | on with [mark,value]
  · exact .orI₁ (.andI (mark.eqTrans off) (value.eqTrans (weight_unselected t x N b off)))
  · exact .orI₂ (.andI (mark.eqTrans on) (value.eqTrans (weight_selected t x N b on)))

/-- The raw counts still apply to arbitrary place lists, including
repetitions and non-units. Both counts run over distinct unit labels. -/
theorem residue_totals (D q places x N b m B H : PTm k) :
    let c := ap2 (sumF ClassOneCount.body) D (pairT q D)
    let r := ap2 (sumF TerminalGainDirectionCount.body) D (pairT places D)
    let v := r*b + monus (phi D) r*offWeight x N b
    let A := residueOrders D q x b
    let W := residueWeights D places x N b
    Γ ⊢[PRAAx] (boxTotal A W m H (phi D) ≐ c*(x*b) + (m*v + phi D*H)) ⋏
      columnTotal W B (phi D) ≐ v + phi D*B := by
  intro c r v A W
  have classes : Γ ⊢[PRAAx] ap2 (sumF (applyEntry ClassOneCount.body)) (phi D)
      (pairT (labels D) (pairT q D)) ≐ c := by
    apply sum_labels
    ipra_enter [_hi,off] using [↓Gcd.subst_gcd]
    ipra_rw [ClassOneCount.body_at]
    exact mul_eq_zero_of_left off
  have marked : Γ ⊢[PRAAx] ap2 (sumF (applyEntry TerminalGainDirectionCount.body)) (phi D)
      (pairT (labels D) (pairT places D)) ≐ r := by
    apply sum_labels
    ipra_enter [_hi,off] using [↓Gcd.subst_gcd]
    ipra_rw [TerminalGainDirectionCount.body_at]
    exact mul_eq_zero_of_left off
  have mass : Γ ⊢[PRAAx] columnTotal W zero (phi D) ≐ v := by
    refine Prf.eqTrans ?_ (congrAdd (congrMul marked (.eqRefl b))
      (congrMul (congrMonus (.eqRefl (phi D)) marked) (.eqRefl (offWeight x N b))))
    refine (sum_by_bit (Γ := Γ) (applyEntry TerminalGainDirectionCount.body) columnRow
      (phi D) (pairT (labels D) (pairT places D)) (pairT W zero) (offWeight x N b) b ?_).andE₂
    ipra_enter [hi] using [W,subst_residueWeights,subst_labels,subst_offWeight,phi]
    exact (residue_cells _ (Syn.shift q) _ _ _ _ _ hi).andE₂
  refine .andI ?_ ?_
  · refine Prf.eqTrans ?_ (congrAdd (congrMul classes (.eqRefl (x*b)))
      (congrAdd (congrMul (.eqRefl m) mass) (.eqRefl (phi D*H))))
    unfold boxTotal columnTotal
    ipra_sum_lin on (phi D) [hi] using [A,W,subst_residueOrders,subst_residueWeights,subst_labels,phi]
    ipra_rw [box_row_at,column_row_at,add_zero]
    exact congrAdd (residue_cells _ _ (Syn.shift places) _ (Syn.shift N) _ _ hi).andE₁ (.eqRefl _)
  · refine Prf.eqTrans ?_ (congrAdd mass (.eqRefl (phi D*B)))
    unfold columnTotal
    ipra_sum_lin on (phi D) [_hi] using [W,subst_residueWeights,phi]
    ipra_rw [column_row_at,column_row_at,add_zero]

/-- For a complete class-one fibre and distinct selected units,
only the fibre size, list length and totient occur in the formula. -/
theorem stage_totals (D q places x N b m h j g c : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (read : Γ ⊢[PRAAx] D ≐ c*q)
    (units : Γ ⊢[PRAAx] Fm.all ((rem (var 0) (Syn.shift q) ≐ rem one (Syn.shift q)) ⟶
      gcd (var 0) (Syn.shift D) ≐ one))
    (inj : Γ ⊢[PRAAx] TerminalGainPlaceMembership.distinct places)
    (members : Γ ⊢[PRAAx] TerminalGainSelectedCount.members q D places) :
    let v := length places*b + monus (phi D) (length places)*offWeight x N b
    Γ ⊢[PRAAx] (stageDegree D q places x N b m h j g ≐
      c*(x*b) + (m*v + phi D*boxOffset m h j g)) ⋏
      columnTotal (residueWeights D places x N b) (columnOffset m h j g) (phi D) ≐
        v + phi D*columnOffset m h j g := by
  intro v
  have totals := residue_totals (Γ := Γ) D q places x N b m (columnOffset m h j g) (boxOffset m h j g)
  have fibre := ClassOneCount.count q D c hq read units
  have size := TerminalGainDirectionCount.selected_count q D places inj members
  have weights := congrAdd (congrMul size (.eqRefl b))
    (congrMul (congrMonus (.eqRefl (phi D)) size) (.eqRefl (offWeight x N b)))
  exact .andI (totals.andE₁.eqTrans (congrAdd (congrMul fibre (.eqRefl _))
    (congrAdd (congrMul (.eqRefl m) weights) (.eqRefl _))))
    (totals.andE₂.eqTrans (congrAdd weights (.eqRefl _)))

#print axioms residue_totals
#print axioms stage_totals

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
