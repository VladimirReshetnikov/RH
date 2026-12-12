import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselProbeInvariant

/-! Turn simultaneous invariance of the entries of each translation
into commutation with the full split action. -/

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
open SpreadRestriction (select subst_select select_at entry)
open GaussianRationalPermutationSum (contract subst_contract boundedRange subst_boundedRange range_at inverse_at)
open GaussianTranslatedNonconstant (recode subst_recode recode_congr)
open GaussianScalarColumnSelection (cell_congr)
open SpreadInducedAction (commutes subst_commutes stable subst_stable)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def preserves (f : PTm 2) (S M y A : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift S) ⟶
    invariance f (Syn.shift M) (pairT (var 0) (Syn.shift y)) (Syn.shift A))

def preservesAll (f U : PTm 2) (G S M z y : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift G) ⟶
    preserves f (Syn.shift S) (Syn.shift M) (Syn.shift y) (inst2 U (var 0) (Syn.shift z)))

ipra_subst preserves [Syn.subst_shift,Syn.shift_subst]
ipra_subst preservesAll [Syn.subst_shift,Syn.shift_subst]

theorem row_stability (f g : PTm 2) (S M x y A : PTm n)
    (h : Γ ⊢[PRAAx] rowAction f g S M x y) (e : Γ ⊢[PRAAx] preserves f S M y A) :
    Γ ⊢[PRAAx] stable (operators f) A S M (pairT M y) := by
  unfold stable
  ipra_enter [hi] with [h] using [subst_rowAction,subst_commutes]
  ipra_rw [operator_at] using [subst_commutes]
  exact commuting_entries f g _ _ _ (row_action_at h hi).andE₁ (e.allOpen.wk.impE hi)

theorem row_commuting (f g U : PTm 2) (G S M x y z : PTm n)
    (h : Γ ⊢[PRAAx] rowAction f g S M x y) (e : Γ ⊢[PRAAx] preservesAll f U G S M z y) :
    Γ ⊢[PRAAx] commuting U (operators f) G S M z (pairT M y) := by
  unfold commuting
  ipra_enter [hi] with [h] using [subst_rowAction,subst_stable]
  exact row_stability f g _ _ _ _ _ h (e.allOpen.wk.impE hi)

#print axioms row_stability
#print axioms row_commuting

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
