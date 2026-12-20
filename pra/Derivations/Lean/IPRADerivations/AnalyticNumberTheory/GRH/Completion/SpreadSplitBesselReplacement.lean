import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselCombination
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselReadback
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussRounded

/-! Compare the selected linear combinations before and after
the trace correction. The input only has to give the uncorrected
diagonal on the actual survivor list. -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (bounded distanceBounded subst_bounded subst_distanceBounded)
open GaussianRationalConjugation (point_bound)
open GaussianRationalRoundedPower (distance_mul_left_one)
open SpreadClassPairing (combination combination_at entries)
open SpreadGramError (inner mixed_at)
open SpreadSingular (groupWord subst_groupWord)
open SpreadDualVolume (upper subst_upper)
open SpreadSplit.Dilation (subst_slot subst_phase)
open SpreadKrylov (subst_cut)
open CharacterRootObservation (subst_rootSample)
open GaussianScalarColumnSelection (cell_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst native [subst_slot,subst_phase,subst_cut,subst_upper,subst_rootSample]

def expected (p r k s d q g : PTm n) :=
  diagonalValue d (native p r k s q (groupWord p (dimension r k) s g))

ipra_subst expected [subst_native,subst_diagonalValue]

theorem cell_error (U : PTm 2) (p r k s d W z g i j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hw : Γ ⊢[PRAAx] le one W)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d)
    (diag : Γ ⊢[PRAAx] cell (inst2 U g z) i i ≐ expected p r k s d (precision p W) g) :
    let y := datum p r k s d (precision p W) z
    Γ ⊢[PRAAx] distanceBounded (cell (inst2 (action U) g y) i j)
      (cell (inst2 U g z) i j) one (d*W) := by
  intro y
  ipra_cases (eq_or_ne i j) as [same,diff] with [hp,hw,hi,hj,diag]
  · exact distance_congr (cell_congr (.eqRefl _) (.eqRefl _) same)
      (diag.eqSymm.eqTrans (cell_congr (.eqRefl _) (.eqRefl _) same)) (.eqRefl _) (.eqRefl _)
      (diagonal_error U p r k s d W z g i hp hw hi)
  · have eq := (cell_congr (action_at (Γ := _) U p r k s d (precision p W) z g)
      (.eqRefl _) (.eqRefl _)).eqTrans (separate _ _ _ _ _ hi hj diff)
    exact distance_congr eq.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (MetricTactics.distance_refl (Common.one_le_mul _ _ (le_trans (Common.one_le_succ i) hi) hw))

ipra_subst precision [SpreadNeighborTable.subst_clock]

def originalRow (U : PTm 2) (G p r k s d W z i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift G) ⟶
    cell (inst2 U (var 0) (Syn.shift z)) (Syn.shift i) (Syn.shift i) ≐
      expected (Syn.shift p) (Syn.shift r) (Syn.shift k) (Syn.shift s)
        (Syn.shift d) (precision (Syn.shift p) (Syn.shift W)) (var 0))

theorem combination_error (X U : PTm 2) (G K x p r k s d W z i j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hw : Γ ⊢[PRAAx] le one W)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d)
    (bound : Γ ⊢[PRAAx] capped X G K x)
    (diag : Γ ⊢[PRAAx] originalRow U G p r k s d W z i) :
    let y := datum p r k s d (precision p W) z
    Γ ⊢[PRAAx] distanceBounded (cell (combination X (action U) G d x y) i j)
      (cell (combination X U G d x z) i j) (G*K) (d*W) := by
  intro y
  have hd := le_trans (Common.one_le_succ i) hi
  refine paired_error _ _ _ _ _ _ _ _ _ _ _ _ (Common.one_le_mul _ _ hd hw) hi hj bound ?_
  unfold near y
  ipra_enter [hg] with [hp,hw,hi,hj] using [subst_datum,subst_precision]
  exact cell_error U _ _ _ _ _ _ _ _ _ _ hp hw hi hj (diag.allOpen.wk.impE hg)

#print axioms cell_error
#print axioms combination_error

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
