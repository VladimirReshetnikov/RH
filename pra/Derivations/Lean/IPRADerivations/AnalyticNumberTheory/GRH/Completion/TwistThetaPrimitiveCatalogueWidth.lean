import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPrimitiveCatalogueFunding
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPrimitiveCatalogueSelector
import IPRADerivations.Core.EvalTactics

/-! The detector budget at any positive width, with the exact number
of marked candidates that the reciprocal mass comparison consumes. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPrimitiveCatalogueWidth

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalConvexSecants (nonnegative)
open RationalNonnegativePowers (fraction_congr)
open GeneratedExponentTables (count)
open TwistChoiceCount (meanConst)
open TwistChoiceSelection (parameters markedCount)
open TwistThetaCatalogueScoreEntry (unmarked_entry_le)
open TwistThetaDetectorSchedule (paid_marked_at_width)
open TwistThetaDetectorScoreReadback (matrixScoreRows matrix_marked_total_eq)
open TwistThetaPrimitiveCatalogueEntries (catalogueDataAtTime scoresAtTime)
open TwistThetaPrimitiveCataloguePositive (entry_nonnegative_at_time)
open TwistThetaPrimitiveCatalogueFunding (catalogue_paid_at_width)
open TwistThetaPrimitiveCatalogueSelector (chart scale)
open TwistThetaRationalDetectorCount (detector count_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def selectorData (q k W s p z : PTm n) : PTm n :=
  pairT (pairT (succ (count q)) (catalogueDataAtTime q (pw (q*W) k) s p z)) ((q*W)*(q*W))

abbrev score := matrixScoreRows scoresAtTime chart
abbrev selector := detector score scale

theorem chart_read (q a k W s p z : PTm n) :
    Γ ⊢[PRAAx] inst1 chart (parameters q a (selectorData q k W s p z)) ≐
      pairT (succ (count q)) (catalogueDataAtTime q (pw (q*W) k) s p z) := by
  simp only [chart, inst1, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero]
  ipra_pair_simp using [parameters, selectorData]

theorem scale_read (q a k W s p z : PTm n) :
    Γ ⊢[PRAAx] inst1 scale (parameters q a (selectorData q k W s p z)) ≐ (q*W)*(q*W) := by
  simp only [scale, inst1, subst_sndT, Syn.subst_var, Matrix.cons_val_zero]
  ipra_pair_simp using [parameters, selectorData]

/-- At width `W` the actual theta detector marks at most
`2*q*meanConst k*D/W` candidates up to the matching prime cutoff `D`. -/
theorem marked_count_paid (q a k W s p z pᵣ : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hW : Γ ⊢[PRAAx] le one W) (hk : Γ ⊢[PRAAx] le two k) :
    let D := pw q (pred (two*k))*pw W (two*k)
    let y := parameters q a (selectorData q k W s p z)
    Γ ⊢[PRAAx] le (W*markedCount selector D y) (two*q*meanConst k*D) := by
  intro D y
  let T := pw (q*W) k
  let d := selectorData q k W s p z
  let M := markedCount selector D y
  let A := q*meanConst k*(T*T)*(q*W)
  have read := matrix_marked_total_eq (Γ := Γ) selector scoresAtTime chart D (succ (count q)) y
    (catalogueDataAtTime q T s p z) (chart_read q a k W s p z)
  have budget := catalogue_paid_at_width selector q k W s p z pᵣ a d hq hW hk
  have cap : Γ ⊢[PRAAx] le one ((q*W)*(q*W)) := by ipra_pos with [hq, hW]
  have scaleEq := scale_read (Γ := Γ) q a k W s p z
  have scoreBound := count_bound score scale D q a d A one (le_refl one)
    (le_congr (.eqRefl _) scaleEq.eqSymm cap)
    (rationalLE_congr read (fraction_congr (by unfold A; ipra_ring) (.eqRefl one)) budget)
  have charged : Γ ⊢[PRAAx] le ((q*W)*(q*W)*M) (two*q*meanConst k*(T*T)*(q*W)) := by
    refine le_congr ((Common.mul_one_right (inst1 scale y*M)).eqTrans (congrMul scaleEq (.eqRefl M))) ?_ scoreBound
    unfold A
    ipra_ring
  exact paid_marked_at_width q k W M hq (le_trans Common.one_le_two hk) hW charged

/-- Every primitive score at the same unmarked address is at most half
the detector threshold, uniformly over positive widths. -/
theorem unmarked_primitive_entry (i o q a k W s p z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hW : Γ ⊢[PRAAx] le one W)
    (ho : Γ ⊢[PRAAx] lt o (succ (count q)))
    (off : Γ ⊢[PRAAx] inst2 selector (succ i) (parameters q a (selectorData q k W s p z)) ≐ zero) :
    let T := pw (q*W) k
    Γ ⊢[PRAAx] rationalLE (inst3 scoresAtTime i o (catalogueDataAtTime q T s p z))
      (fraction ((q*W)*(q*W)) two) := by
  intro T
  let v := catalogueDataAtTime q T s p z
  have hT : Γ ⊢[PRAAx] le one T := by ipra_pos with [hq, hW] using [T]
  have positive : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (succ (count q))) ⟶
      nonnegative (inst3 scoresAtTime (Syn.shift i) (var 0) (Syn.shift v))) := by
    ipra_enter [row] with [hT] using [v, TwistThetaPrimitiveCatalogueEntries.subst_catalogueDataAtTime]
    exact entry_nonnegative_at_time (Syn.shift i) (var 0) (Syn.shift q) (Syn.shift T)
      (Syn.shift s) (Syn.shift p) (Syn.shift z) hT row
  have bounded := unmarked_entry_le scoresAtTime chart scale i o (succ (count q))
    (parameters q a (selectorData q k W s p z)) v (chart_read q a k W s p z) ho positive off
  exact rationalLE_congr (.eqRefl _) (fraction_congr (scale_read q a k W s p z) (.eqRefl two)) bounded

#print axioms unmarked_primitive_entry
#print axioms marked_count_paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPrimitiveCatalogueWidth
