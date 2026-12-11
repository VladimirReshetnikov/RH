import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPrimitiveCataloguePositive
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaCatalogueScoreEntry
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.EvalTactics

/-! The selector reads the scheduled primitive-character catalogue and the
scheduled cutoff from the same argument as the prime-candidate test. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPrimitiveCatalogueSelector

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalConvexSecants (nonnegative)
open RationalNonnegativePowers (fraction_congr)
open GeneratedExponentTables (count)
open TwistChoiceCount (detectorBound)
open TwistChoiceSelection (parameters)
open TwistThetaCatalogueScoreEntry (unmarked_entry_le)
open TwistThetaDetectorScoreReadback (matrixScoreRows)
open TwistThetaPrimitiveCatalogueEntries (catalogueData scores)
open TwistThetaPrimitiveCataloguePositive (entry_nonnegative)
open TwistThetaRationalDetectorCount (detector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def selectorData (q k h s p z : PTm n) : PTm n :=
  pairT (pairT (succ (count q)) (catalogueData q k h s p z)) (detectorBound q k h)

def chart : PTm 1 := fstT (sndT (sndT (var 0)))
def scale : PTm 1 := sndT (sndT (sndT (var 0)))

abbrev score := matrixScoreRows scores chart
abbrev selector := detector score scale

theorem chart_read (q a k h s p z : PTm n) :
    Γ ⊢[PRAAx] inst1 chart (parameters q a (selectorData q k h s p z)) ≐
      pairT (succ (count q)) (catalogueData q k h s p z) := by
  simp only [chart, inst1, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero]
  ipra_pair_simp using [parameters, selectorData]

theorem scale_read (q a k h s p z : PTm n) :
    Γ ⊢[PRAAx] inst1 scale (parameters q a (selectorData q k h s p z)) ≐ detectorBound q k h := by
  simp only [scale, inst1, subst_sndT, Syn.subst_var, Matrix.cons_val_zero]
  ipra_pair_simp using [parameters, selectorData]

/-- An unmarked prime passes the same half-scale bound for every retained
primitive row and for the appended principal row. -/
theorem unmarked_primitive_entry (i o q a k h s p z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (succ (count q)))
    (off : Γ ⊢[PRAAx] inst2 selector (succ i) (parameters q a (selectorData q k h s p z)) ≐ zero) :
    Γ ⊢[PRAAx] rationalLE (inst3 scores i o (catalogueData q k h s p z))
      (fraction (detectorBound q k h) two) := by
  have positive : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (succ (count q))) ⟶
      nonnegative (inst3 scores (Syn.shift i) (var 0) (Syn.shift (catalogueData q k h s p z)))) := by
    ipra_enter [row] with [hq]
    exact entry_nonnegative (Syn.shift i) (var 0) (Syn.shift q) (Syn.shift k) (Syn.shift h)
      (Syn.shift s) (Syn.shift p) (Syn.shift z) hq row
  have bounded := unmarked_entry_le scores chart scale i o (succ (count q))
    (parameters q a (selectorData q k h s p z)) (catalogueData q k h s p z)
    (chart_read q a k h s p z) ho positive off
  exact rationalLE_congr (.eqRefl _) (fraction_congr (scale_read q a k h s p z) (.eqRefl two)) bounded

#print axioms chart_read
#print axioms scale_read
#print axioms unmarked_primitive_entry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPrimitiveCatalogueSelector
