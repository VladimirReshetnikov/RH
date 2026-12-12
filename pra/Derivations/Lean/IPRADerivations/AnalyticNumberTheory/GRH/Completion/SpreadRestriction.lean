import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRestrictedEnergy
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGramNormalization

/-! A coordinate restriction along an inclusion is a matrix with
orthonormal rows. The inverse is needed only on the image. -/

set_option autoImplicit false
set_option maxHeartbeats 370000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRestriction

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (delta subst_delta delta_canonical table subst_table table_lookup)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalRightInverseRank (identityCells identityRow subst_identityRow)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianTranslatedNonconstant (recode recode_eq recode_congr)
open GaussianRationalConjugation (point_congr)
open SpreadGramError (delta_star)
open SpreadOrthogonalProjector (adjoint_at subst_adjoint)
open SpreadMatrixCompression (rowGram)
open SpreadInducedAction (coisometry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def inclusion (f g : PTm 2) (J M z : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift J) ⟶
    let k := inst2 f (var 0) (Syn.shift z)
    lt k (Syn.shift M) ⋏ inst2 g k (Syn.shift z) ≐ var 0)

def select (f : PTm 2) (J M z : PTm n) :=
  table (delta (inst2 f (var 0) (var 2)) (var 1)) J M z

ipra_subst inclusion [Syn.subst_shift,Syn.shift_subst]
ipra_subst select

theorem image (f g : PTm 2) (J M z i : PTm n) (h : Γ ⊢[PRAAx] inclusion f g J M z)
    (hi : Γ ⊢[PRAAx] lt i J) :
    Γ ⊢[PRAAx] lt (inst2 f i z) M ⋏ inst2 g (inst2 f i z) z ≐ i := by
  ipra_elim h at i with [hi] using [inclusion]

theorem entry (f : PTm 2) (J M z i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i J) (hj : Γ ⊢[PRAAx] lt j M) :
    Γ ⊢[PRAAx] cell (select f J M z) i j ≐ delta (inst2 f i z) j := by
  refine (table_lookup _ _ _ _ _ _ hi hj).eqTrans ?_
  ipra_eval [inst3,subst_delta,subst_inst2]

private def column : PTm 2 := cell (fstT (var 1)) (var 0) (sndT (var 1))

private theorem column_at (A j i : PTm n) :
    Γ ⊢[PRAAx] inst2 column i (pairT A j) ≐ cell A i j := by
  ipra_eval [column,subst_cell]

theorem select_at (f : PTm 2) (J M z A N i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i J) (hj : Γ ⊢[PRAAx] lt j N)
    (hk : Γ ⊢[PRAAx] lt (inst2 f i z) M) :
    Γ ⊢[PRAAx] cell (rightMap (select f J M z) A J M N) i j ≐ recode (cell A (inst2 f i z) j) := by
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_
    ((GaussianRationalMatrixFiniteSums.sum_delta column M _ (pairT A j) hk).eqTrans (recode_congr (column_at _ _ _))))
  refine GaussianRationalFiniteSum.sum_congr_bounded _ (GaussianRationalMatrixFiniteSums.deltaBody column) M _
    (pairT (inst2 f i z) (pairT A j)) ?_
  ipra_enter [ht] with [hi] using [subst_select,subst_scalarData]
  exact (scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr (entry f _ _ _ _ _ hi ht) (column_at _ _ _).eqSymm).eqTrans
      (GaussianRationalMatrixFiniteSums.delta_body_at _ _ _ _).eqSymm)

theorem delta_image (f g : PTm 2) (i j z : PTm n)
    (hi : Γ ⊢[PRAAx] inst2 g (inst2 f i z) z ≐ i)
    (hj : Γ ⊢[PRAAx] inst2 g (inst2 f j z) z ≐ j) :
    Γ ⊢[PRAAx] delta (inst2 f i z) (inst2 f j z) ≐ delta i j := by
  refine .orE (eq_or_ne i j) ?_ ?_
  · exact (delta_equal _ _ (congrInst2 f Prf.hyp0 (.eqRefl _))).eqTrans
      (delta_equal _ _ Prf.hyp0).eqSymm
  · refine (delta_unequal _ _ (.impI ?_)).eqTrans (delta_unequal _ _ Prf.hyp0).eqSymm
    exact Prf.hyp1.impE (hi.wk.wk.eqSymm.eqTrans
      ((congrInst2 g Prf.hyp0 (.eqRefl _)).eqTrans hj.wk.wk))

theorem orthonormal (f g : PTm 2) (J M z : PTm n) (h : Γ ⊢[PRAAx] inclusion f g J M z) :
    Γ ⊢[PRAAx] coisometry (select f J M z) J M := by
  unfold coisometry identityCells rowGram
  ipra_enter [hi] with [h] using [subst_identityRow,subst_inclusion,subst_select,subst_adjoint,subst_rightMap]
  unfold identityRow
  ipra_enter [hj] with [hi,h] using [subst_inclusion,subst_select,subst_adjoint,subst_rightMap]
  have a := image _ _ _ _ _ _ h hi
  have b := image _ _ _ _ _ _ h hj
  have e := (adjoint_at _ _ _ _ _ hj a.andE₁).eqTrans
    ((point_congr (entry f _ _ _ _ _ hj a.andE₁)).eqTrans
      ((delta_star _ _).eqTrans (delta_image f g _ _ _ a.andE₂ b.andE₂)))
  have r := (recode_congr e).eqTrans (recode_eq _ (delta_canonical _ _))
  exact (recode_congr ((select_at f _ _ _ _ _ _ _ hi hj a.andE₁).eqTrans r)).eqTrans
    (recode_eq _ (delta_canonical _ _))

#print axioms orthonormal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRestriction
