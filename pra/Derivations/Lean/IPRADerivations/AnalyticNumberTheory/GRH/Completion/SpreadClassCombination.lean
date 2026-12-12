import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadColumnPairing
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics

/-! The matrix obtained by pairing a coefficient list with a family
of square matrices. The trace is the pairing with the individual
traces, before averaging over conjugates. -/

set_option autoImplicit false
set_option maxHeartbeats 200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassPairing

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalConjugation (point subst_point)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open GaussianRationalFubini (row column rowFirst columnFirst)
open SpreadGramError (inner subst_inner mixed_at)
open SpreadMatrixTrace (tr subst_tr diagonal_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def entries (T : PTm 2) : PTm 2 :=
  let a := var 1
  cell (inst2 T (var 0) (sndT (sndT a))) (fstT a) (fstT (sndT a))

def mix (X T : PTm 2) : PTm 3 :=
  let a := var 2
  inner X (entries T) (fstT a) (fstT (sndT a)) (pairT (var 0) (pairT (var 1) (sndT (sndT a))))

def combination (X T : PTm 2) (N d x y : PTm n) := table (mix X T) d d (pairT N (pairT x y))

def character (T : PTm 2) : PTm 2 := tr (inst2 T (var 0) (sndT (var 1))) (fstT (var 1))

ipra_subst combination

theorem entry_at (T : PTm 2) (g i j y : PTm n) :
    Γ ⊢[PRAAx] inst2 (entries T) g (pairT i (pairT j y)) ≐ cell (inst2 T g y) i j := by
  change Γ ⊢[PRAAx] Syn.subst ![g,pairT i (pairT j y)] (entries T) ≐ _
  simp only [entries,subst_cell,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [subst_cell,subst_inst2]

theorem combination_at (X T : PTm 2) (N d x y i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] cell (combination X T N d x y) i j ≐ inner X (entries T) N x (pairT i (pairT j y)) := by
  refine (table_lookup (mix X T) _ _ _ _ _ hi hj).eqTrans ?_
  simp only [mix,subst_inner,subst_fstT,subst_sndT,subst_pairT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  ipra_rw* [fst_pair,snd_pair] using [subst_inner]

theorem character_at (T : PTm 2) (g d y : PTm n) :
    Γ ⊢[PRAAx] inst2 (character T) g (pairT d y) ≐ tr (inst2 T g y) d := by
  change Γ ⊢[PRAAx] Syn.subst ![g,pairT d y] (character T) ≐ _
  simp only [character,subst_tr,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [subst_tr,subst_inst2]

def diag (X T : PTm 2) : PTm 3 :=
  qmul (point (inst2 X (var 0) (fstT (var 2))))
    (cell (inst2 T (var 0) (sndT (var 2))) (var 1) (var 1))

theorem diag_at (X T : PTm 2) (g j x y : PTm n) :
    Γ ⊢[PRAAx] inst3 (diag X T) g j (pairT x y) ≐
      qmul (point (inst2 X g x)) (cell (inst2 T g y) j j) := by
  simp only [inst3,diag,subst_qmul,subst_point,subst_cell,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  refine qmul_congr (GaussianRationalConjugation.point_congr
    (congrInst2 X (.eqRefl _) (fst_pair x y))) ?_
  ipra_rw [snd_pair x y] using [subst_cell,subst_inst2]

theorem trace_combination (X T : PTm 2) (N d x y : PTm n) :
    Γ ⊢[PRAAx] tr (combination X T N d x y) d ≐ inner X (character T) N x (pairT d y) := by
  refine Prf.eqTrans ?_ ((GaussianRationalFubini.fubini (diag X T) N d (pairT x y)).eqSymm.eqTrans ?_)
  · unfold tr
    ipra_qsum_congr [hi] using [subst_combination]
    rw [diagonal_at]
    refine (combination_at X T _ _ _ _ _ _ hi hi).eqTrans ?_
    unfold SpreadGramError.inner
    ipra_qsum_congr [hg]
    exact (mixed_at X (entries T) _ _ _).eqTrans
      ((qmul_congr (.eqRefl _) (entry_at _ _ _ _ _)).eqTrans (diag_at X T _ _ _ _).eqSymm)
  · unfold SpreadGramError.inner
    ipra_qsum_congr [hg]
    refine Prf.eqTrans ?_ ((mixed_at X (character T) _ _ _).eqTrans
      (qmul_congr (.eqRefl _) (character_at _ _ _ _))).eqSymm
    unfold tr
    ipra_qsum_congr [hi] using [subst_point]
    rw [diagonal_at]
    exact diag_at X T _ _ _ _

#print axioms trace_combination

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassPairing
