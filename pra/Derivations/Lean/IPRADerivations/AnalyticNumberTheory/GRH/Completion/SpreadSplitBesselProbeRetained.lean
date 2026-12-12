import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselProbeEnergy

/-! Apply the scalar bound to the columns actually removed by
the split projector. Both group actions are arbitrary unitary
representations of the same group. -/

set_option autoImplicit false
set_option maxHeartbeats 360000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr qsub_congr)
open GaussianRationalHorner (qmul qadd canonical subst_qmul subst_qadd)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalConjugation (point subst_point point_congr)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianPositiveRealArithmetic (positive positive_add positive_multiply positive_congr
  positive_natural subst_positive)
open SpreadProjectionPairing (orthogonal)
open SpreadMatrixCompression renaming energy → massSq, subst_energy → subst_massSq
open SpreadMatrixTrace (same subst_same read chain pre post flip tr subst_tr trace_eq)
open SpreadOrthogonalProjector (adjoint subst_adjoint gram subst_gram)
open SpreadClassPairing (combination subst_combination character character_at coeff symmetrize)
open SpreadGramError (inner subst_inner)
open SpreadLevelScale (coefficient share)
open SpreadSingular (survivors)
open SpreadRamifiedBudget (accuracy)
open SpreadClassMass (price)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem probe_retained (U D E : PTm 2) (p N s A m b M d G Y H y z V F B l u J L r : PTm n)
    (field : Γ ⊢[PRAAx] SpreadSingular.field p N)
    (hj : Γ ⊢[PRAAx] le one J) (hd : Γ ⊢[PRAAx] le one d) (hl : Γ ⊢[PRAAx] le one L) :
    let S := survivors p N s
    let K := coefficient b
    let P := RegularFrame.ideal p N s A m
    let a := observedAt J d (frameData H M d y) V F B l u
    (Γ ⊢[PRAAx] unitary D S M (parameters p N s) y) →
    (Γ ⊢[PRAAx] unitary E S B (parameters p N s) u) →
    (Γ ⊢[PRAAx] commuting U D G S M z y) →
    (Γ ⊢[PRAAx] same Y (stretch H M d (accuracy b)) M d) →
    (Γ ⊢[PRAAx] positive (qsub (naturalPoint (L*(J*d))) (massSq V B l))) →
    (Γ ⊢[PRAAx] price (J*d) (L*K*K) (massSq F B l)) →
    (Γ ⊢[PRAAx] positive (qsub (naturalPoint (J*d*num 64)) (symmetrize (num 16*(J*d)) r))) →
    (Γ ⊢[PRAAx] excess (pairing (observations (amplitude D) E) S K P a) r) →
    (Γ ⊢[PRAAx] retainedTests U (retained D p N s A m M y) G M d z Y) := by
  intro S K P a rep aux commute hx hv hf ref hs
  have action := ideal_action D p N s A m M y field rep
  have auxAction := ideal_action E p N s A m B u field aux
  have cols := removed_columns D H Y S P M d b y hx
  have projected := projected_frame D _ _ _ _ _ _ _ _ action cols
  exact .andI (stable_keep firstRow D U _ _ _ _ _ _ commute) (.andI (keep_projection _ _ action)
    (observation_energy _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hj hd hl projected auxAction hv hf ref hs))

#print axioms probe_retained

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
