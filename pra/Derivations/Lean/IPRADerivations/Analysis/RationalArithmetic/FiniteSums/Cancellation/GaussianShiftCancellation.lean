import IPRADerivations.Analysis.Integration.RiemannSums.GaussianRealMeans
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianSummandLift
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Core.LogicTactics

/-! Cancel a correlation row by averaging over shifts of its index.
Each shift permutes the row, while the sum over shifts vanishes at
each index. This works for orbits of arbitrary positive length. -/

set_option autoImplicit false
set_option maxHeartbeats 390000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassMass

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul qzero subst_qzero)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open GaussianRationalFubini (row column rowFirst columnFirst)
open GaussianRationalFiniteSum (sum sum_canonical)
open GaussianRationalPermutationSum (mappedBody contract subst_contract permutation_sum)
open GaussianRationalRiemannRefinement (constantBody weight)
open SpreadClassPairing (liftBody lift_at)
open GaussianRealMeans (average_columns)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def shifts (X p : PTm 2) : PTm 3 :=
  inst2 (mappedBody (liftBody X) p) (var 1) (pairT (var 0) (var 2))

theorem shift_at (X p : PTm 2) (i j x : PTm n) :
    Γ ⊢[PRAAx] inst3 (shifts X p) j i x ≐ inst2 X (inst2 p i (pairT j x)) x := by
  simp only [shifts,inst3,subst_inst2,subst_pairT,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,GaussianRationalPermutationSum.inst2_mappedBody]
  exact lift_at _ _ _ _

theorem shift_sum (X p q : PTm 2) (N j x : PTm n)
    (h : Γ ⊢[PRAAx] contract p q N (pairT j x)) :
    Γ ⊢[PRAAx] row (shifts X p) j N x ≐ sum X N x := by
  unfold contract at h
  ipra_rcases h as ⟨hp,hq,hl,hr⟩
  have e := permutation_sum (liftBody X) p q N _ hp hq hl hr
  refine Prf.eqTrans ?_ (e.eqTrans ?_)
  · ipra_qsum_congr [hi]
    exact (shift_at X p _ _ _).eqTrans (lift_at _ _ _ _).eqSymm
  · ipra_qsum_congr [hi]
    exact lift_at _ _ _ _

theorem average_lines (X p q : PTm 2) (N J x : PTm n)
    (hj : Γ ⊢[PRAAx] le one J)
    (perms : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift J) ⟶
      contract p q (Syn.shift N) (pairT (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] qmul (weight one one J) (columnFirst (shifts X p) J N x) ≐ sum X N x := by
  have rows : Γ ⊢[PRAAx] rowFirst (shifts X p) J N x ≐ sum constantBody J (sum X N x) := by
    ipra_qsum_congr [ha] using [GaussianRationalFiniteSum.subst_sum]
    exact shift_sum _ _ _ _ _ _ (perms.allOpen.wk.impE ha)
  exact average_columns rows hj (sum_canonical _ _ _)

def canceling (X p q : PTm 2) (N J x : PTm n) : Fm PTm n :=
  le one J ⋏
  .all (lt (var 0) (Syn.shift J) ⟶ contract p q (Syn.shift N) (pairT (var 0) (Syn.shift x))) ⋏
  .all (lt (var 0) (Syn.shift N) ⟶ column (shifts X p) (var 0) (Syn.shift J) (Syn.shift x) ≐ qzero)

ipra_subst canceling [Syn.subst_shift,Syn.shift_subst,GaussianRationalFubini.subst_column]

theorem cancel_row (X p q : PTm 2) (N J x : PTm n)
    (h : Γ ⊢[PRAAx] canceling X p q N J x) :
    Γ ⊢[PRAAx] sum X N x ≐ qzero := by
  unfold canceling at h
  ipra_rcases h as ⟨hj,perms,vanish⟩
  have cols : Γ ⊢[PRAAx] columnFirst (shifts X p) J N x ≐ qzero := by
    ipra_qsum_zero [hi]
    exact vanish.allOpen.wk.impE hi
  exact (average_lines X p q N J x hj perms).eqSymm.eqTrans
    ((qmul_congr (.eqRefl _) cols).eqTrans (qmul_zero_right _))

#print axioms cancel_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassMass
