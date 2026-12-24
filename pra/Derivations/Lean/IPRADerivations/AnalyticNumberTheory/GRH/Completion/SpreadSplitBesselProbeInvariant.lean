import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianPermutationSelector
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselProbeComparison

/-! For a general translating matrix, check only the invariance of
its entries under simultaneous movement of their two indices. -/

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

def invarianceRow (f : PTm 2) (M u A i : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift M) ⟶
    recode (cell (Syn.shift A) (inst2 f (Syn.shift i) (Syn.shift u))
      (inst2 f (var 0) (Syn.shift u))) ≐ recode (cell (Syn.shift A) (Syn.shift i) (var 0)))

def invariance (f : PTm 2) (M u A : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift M) ⟶ invarianceRow f (Syn.shift M) (Syn.shift u) (Syn.shift A) (var 0))

ipra_subst invarianceRow [Syn.subst_shift,Syn.shift_subst]
ipra_subst invariance [Syn.subst_shift,Syn.shift_subst]

theorem invariance_at {f : PTm 2} {M u A i j : PTm n} (h : Γ ⊢[PRAAx] invariance f M u A)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j M) :
    Γ ⊢[PRAAx] recode (cell A (inst2 f i u) (inst2 f j u)) ≐ recode (cell A i j) := by
  have r : Γ ⊢[PRAAx] invarianceRow f M u A i := by
    ipra_elim h at i with [hi] using [invariance,subst_invarianceRow]
  ipra_elim r at j with [hj] using [invarianceRow,subst_recode,subst_cell]

theorem commuting_entries (f g : PTm 2) (M u A : PTm n)
    (h : Γ ⊢[PRAAx] contract f g M u) (e : Γ ⊢[PRAAx] invariance f M u A) :
    Γ ⊢[PRAAx] commutes (select f M M u) A M := by
  unfold commutes same SpreadMatrixTrace.row
  ipra_enter [hi,hj] with [h,e] using [subst_select,subst_rightMap,subst_contract,subst_invariance]
  have t := range_at _ _ _ _ h.andE₁ hi
  have s := range_at _ _ _ _ h.andE₂.andE₁ hj
  have a := inverse_at _ _ _ _ _ h.andE₂.andE₂.andE₂ hj
  refine (select_at f _ _ _ _ _ _ _ hi hj t).eqTrans (Prf.eqTrans ?_
    (permuted_column f g _ _ _ _ _ h hi hj).eqSymm)
  exact (recode_congr (cell_congr (.eqRefl _) (.eqRefl _) a.eqSymm)).eqTrans (invariance_at e hi s)

#print axioms invariance_at
#print axioms commuting_entries

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
