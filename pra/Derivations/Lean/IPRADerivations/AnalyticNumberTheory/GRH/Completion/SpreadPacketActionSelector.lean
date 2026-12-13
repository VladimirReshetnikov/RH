import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketActionLift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCoisometryComposition

/-! Read class permutations as exact Gaussian selectors. Left multiplication reads the permuted row, and multiplication by the adjoint on the right reads the permuted column. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketAction

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (delta)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalConjugation (point_congr)
open GaussianTranslatedNonconstant (recode)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData)
open GaussianRationalPowerAlgebra (qmul_commutative)
open SpreadRestriction (select subst_select select_at inclusion subst_inclusion image orthonormal)
open SpreadTranslatedUnitary (isometry)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at)
open SpreadMatrixTrace (same subst_same chain post pre flip)
open SpreadInducedAction (identity_of_same)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem reverse_delta (r s : PTm 2) (i j z : PTm n)
    (hi : Γ ⊢[PRAAx] inst2 s (inst2 r i z) z ≐ i)
    (hj : Γ ⊢[PRAAx] inst2 r (inst2 s j z) z ≐ j) :
    Γ ⊢[PRAAx] delta i (inst2 s j z) ≐ delta (inst2 r i z) j := by
  refine .orE (eq_or_ne i (inst2 s j z)) ?_ ?_
  · exact (delta_equal _ _ Prf.hyp0).eqTrans
      (delta_equal _ _ ((congrInst2 r Prf.hyp0 (.eqRefl _)).eqTrans hj.wk)).eqSymm
  · refine (delta_unequal _ _ Prf.hyp0).eqTrans (delta_unequal _ _ (.impI ?_)).eqSymm
    exact Prf.hyp1.impE (hi.wk.wk.eqSymm.eqTrans (congrInst2 s Prf.hyp0 (.eqRefl _)))

theorem transpose (r s : PTm 2) (N z : PTm n)
    (h : Γ ⊢[PRAAx] inclusion r s N N z) (k : Γ ⊢[PRAAx] inclusion s r N N z) :
    Γ ⊢[PRAAx] same (adjoint (select s N N z) N N) (select r N N z) N N := by
  unfold same SpreadMatrixTrace.row
  ipra_enter [hi,hj] with [h,k] using [subst_select,subst_inclusion,subst_adjoint]
  have e := reverse_delta r s _ _ _ (image _ _ _ _ _ _ h hi).andE₂ (image _ _ _ _ _ _ k hj).andE₂
  refine (adjoint_at _ _ _ _ _ hj hi).eqTrans
    ((point_congr (SpreadRestriction.entry s _ _ _ _ _ hj hi)).eqTrans ?_)
  exact (SpreadGramError.delta_star _ _).eqTrans
    (e.eqTrans (SpreadRestriction.entry r _ _ _ _ _ hi hj).eqSymm)

theorem isometry_of_inverse (r s : PTm 2) (N z : PTm n)
    (h : Γ ⊢[PRAAx] inclusion r s N N z) (k : Γ ⊢[PRAAx] inclusion s r N N z) :
    Γ ⊢[PRAAx] isometry (select r N N z) N :=
  identity_of_same (chain (post (select r N N z) N (transpose s r _ _ k h))
    (pre (select s N N z) N (flip (transpose r s _ _ h k)))) (orthonormal _ _ _ _ _ k)

private def entries : PTm 2 := cell (fstT (var 1)) (sndT (var 1)) (var 0)

private theorem entries_at (A i j : PTm n) : Γ ⊢[PRAAx] inst2 entries j (pairT A i) ≐ cell A i j := by
  ipra_eval [entries,subst_cell]

theorem right_at (r : PTm 2) (M N z A i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N)
    (hk : Γ ⊢[PRAAx] lt (inst2 r j z) N) :
    Γ ⊢[PRAAx] cell (rightMap A (adjoint (select r N N z) N N) M N N) i j ≐
      recode (cell A i (inst2 r j z)) := by
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_
    ((GaussianRationalMatrixFiniteSums.sum_delta entries N _ (pairT A i) hk).eqTrans
      (GaussianTranslatedNonconstant.recode_congr (entries_at _ _ _))))
  refine GaussianRationalFiniteSum.sum_congr_bounded _ (GaussianRationalMatrixFiniteSums.deltaBody entries)
    N _ (pairT (inst2 r j z) (pairT A i)) ?_
  ipra_enter [ht] with [hj] using [subst_select,subst_adjoint,subst_scalarData]
  have e := (adjoint_at _ _ _ _ _ hj ht).eqTrans
    ((point_congr (SpreadRestriction.entry r _ _ (Syn.shift z) _ _ hj ht)).eqTrans
      ((SpreadGramError.delta_star _ _).eqTrans
        (GaussianVandermondeCompletionElimination.delta_symm _ _)))
  exact (scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr (entries_at _ _ _).eqSymm e).eqTrans
      ((qmul_commutative _ _).eqTrans (GaussianRationalMatrixFiniteSums.delta_body_at _ _ _ _).eqSymm))

#print axioms transpose
#print axioms isometry_of_inverse
#print axioms right_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketAction
