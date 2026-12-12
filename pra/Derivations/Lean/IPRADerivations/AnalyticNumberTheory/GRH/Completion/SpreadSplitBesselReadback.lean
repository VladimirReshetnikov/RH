import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselLevel

/-! Read each diagonal entry against the original additive
root, extended by zero. After division by d the correction
costs at most 1/(d W). -/

set_option autoImplicit false
set_option maxHeartbeats 370000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open SpreadSingular (groupWord subst_groupWord)
open SpreadDualVolume (upper subst_upper)
open Dilation (raw rawAt phase slot response subst_slot subst_phase subst_response)
open SpreadKrylov (cut cut_before cut_after subst_cut)
open GaussianRationalHorner (qzero canonical)
open GaussianRationalMetric (qsub_canonical)
open SpreadClassPairing (character character_at)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalRiemannRefinement (weight_bound)
open GaussianRationalRoundedPower (distance_mul_left)
open CharacterRootObservation (rootSample subst_rootSample)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def native (p r k s q w : PTm n) :=
  cut (slot p r k s w) (pw p (upper r k*s)) (rootSample q p (phase p r k s w)) qzero

theorem table_read (p r k s d q z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (table clockProgram) i (pairT d (datum p r k s d q z)) ≐ sample q p i := by
  refine (table_at clockProgram i d (datum p r k s d q z)).eqTrans ?_
  have e : Γ ⊢[PRAAx] modulus (datum p r k s d q z) ≐ p := modulus_at p (dimension r k) s (packet r k d q z)
  ipra_congr (sample (var 0) (var 1) (var 2) : PTm 3) with
    [clock_at p r k s d q z, e, .eqRefl i] using [subst_sample]

theorem entry_error (p r k s d W z w : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hw : Γ ⊢[PRAAx] le one W) :
    let q := precision p W
    let y := pairT d (datum p r k s d q z)
    Γ ⊢[PRAAx] distanceBounded (response (table clockProgram) p r k s y w)
      (native p r k s q w) one W := by
  intro q y
  unfold response native y
  ipra_cases (lt_or_le (slot p r k s w) (pw p (upper r k*s))) as [hit,miss] with [hp,hw]
  · exact distance_congr ((cut_before _ _ hit).eqTrans (table_read _ _ _ _ _ _ _ _)).eqSymm
      (cut_before _ _ hit).eqSymm (.eqRefl _) (.eqRefl _) (sample_error _ _ _ hp hw)
  · exact distance_congr (cut_after _ _ miss).eqSymm (cut_after _ _ miss).eqSymm
      (.eqRefl _) (.eqRefl _) (MetricTactics.distance_refl hw)

theorem scaled_error (x y d W : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hw : Γ ⊢[PRAAx] le one W)
    (h : Γ ⊢[PRAAx] distanceBounded x y one W) :
    Γ ⊢[PRAAx] distanceBounded (diagonalValue d x) (diagonalValue d y) one (d*W) := by
  have a := bound_congr (.eqRefl _) (.eqRefl _) (one_mul d) (weight_bound one one d (le_refl _) hd)
  exact distance_congr (.eqRefl _) (.eqRefl _) (one_mul one) (.eqRefl _) (distance_mul_left hd hw a h)

theorem diagonal_error (U : PTm 2) (p r k s d W z g i : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hw : Γ ⊢[PRAAx] le one W)
    (hi : Γ ⊢[PRAAx] lt i d) :
    let q := precision p W
    let x := datum p r k s d q z
    let w := groupWord p (dimension r k) s g
    Γ ⊢[PRAAx] distanceBounded (cell (inst2 (action U) g x) i i)
      (diagonalValue d (native p r k s q w)) one (d*W) := by
  intro q x w
  have e := GaussianScalarColumnSelection.cell_congr (action_at (Γ := Γ) U p r k s d q z g)
    (.eqRefl i) (.eqRefl i)
  exact distance_congr (e.eqTrans (diagonal _ _ _ _ hi)).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (scaled_error _ _ d W (le_trans (Common.one_le_succ i) hi) hw (entry_error _ _ _ _ _ _ _ _ hp hw))

#print axioms table_read
#print axioms entry_error
#print axioms scaled_error
#print axioms diagonal_error

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
