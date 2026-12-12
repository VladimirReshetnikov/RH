import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceForm

/-! The trace forms of a lattice can carry a common scalar on each
coordinate. This accounts for the different squared-prime scales
used in the two neighboring ranks. Scaling both forms by the same
factor preserves a given isometry, without division in the proof. -/

set_option autoImplicit false
set_option maxHeartbeats 270000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceScale

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalPowerAlgebra (commute_nested)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiniteSum (sum_multiply multiplyBody multiply_body_at sum_congr_bounded)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData subst_scalarData scalar_body_at)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadMatrixTrace (same subst_same)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def line (X A s M i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶ cell (Syn.shift X) (Syn.shift i) (var 0) ≐
    qmul (Syn.shift s) (cell (Syn.shift A) (Syn.shift i) (var 0)))

def scaled (X A s M : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    line (Syn.shift X) (Syn.shift A) (Syn.shift s) (Syn.shift M) (var 0))

ipra_subst line [Syn.subst_shift,Syn.shift_subst,subst_qmul,subst_cell]
ipra_subst scaled [Syn.subst_shift,Syn.shift_subst,subst_line]

variable {X Y A B s M i j : PTm n}

theorem entry (h : Γ ⊢[PRAAx] scaled X A s M) (hi : Γ ⊢[PRAAx] lt i M)
    (hj : Γ ⊢[PRAAx] lt j M) :
    Γ ⊢[PRAAx] cell X i j ≐ qmul s (cell A i j) := by
  have r : Γ ⊢[PRAAx] line X A s M i := by ipra_elim h at i with [hi] using [subst_line]
  ipra_elim r at j with [hj] using [subst_qmul,subst_cell]

theorem times (Z : PTm n) (h : Γ ⊢[PRAAx] scaled X A s M) :
    Γ ⊢[PRAAx] scaled (rightMap X Z M M M) (rightMap A Z M M M) s M := by
  ipra_enter [hi,hj] with [h] using [subst_scaled,subst_rightMap,subst_cell,subst_qmul]
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_
    ((sum_multiply scalarBody _ _ _).eqTrans
      (qmul_congr (.eqRefl _) (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm)))
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hk] with [h,hi] using [subst_scaled,subst_scalarData]
  exact (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr (entry h hi hk) (.eqRefl _)).eqTrans
    ((qmul_associative _ _ _).eqTrans ((qmul_congr (.eqRefl _) (scalar_body_at _ _ _ _ _).eqSymm).eqTrans
      (multiply_body_at _ _ _ _).eqSymm)))

theorem after (Z : PTm n) (h : Γ ⊢[PRAAx] scaled X A s M) :
    Γ ⊢[PRAAx] scaled (rightMap Z X M M M) (rightMap Z A M M M) s M := by
  ipra_enter [hi,hj] with [h] using [subst_scaled,subst_rightMap,subst_cell,subst_qmul]
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_
    ((sum_multiply scalarBody _ _ _).eqTrans
      (qmul_congr (.eqRefl _) (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm)))
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hk] with [h,hj] using [subst_scaled,subst_scalarData]
  exact (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr (.eqRefl _) (entry h hk hj)).eqTrans
    ((commute_nested _ _ _).eqTrans ((qmul_congr (.eqRefl _) (scalar_body_at _ _ _ _ _).eqSymm).eqTrans
      (multiply_body_at _ _ _ _).eqSymm)))

theorem preserves {Z : PTm n} (h : Γ ⊢[PRAAx] scaled X A s M)
    (g : Γ ⊢[PRAAx] scaled Y B s M) (u : Γ ⊢[PRAAx] same (pull A Z M) B M M) :
    Γ ⊢[PRAAx] same (pull X Z M) Y M M := by
  have v : Γ ⊢[PRAAx] scaled (pull X Z M) (pull A Z M) s M := after _ (times _ h)
  ipra_enter [hi,hj] with [v,g,u] using [subst_scaled,subst_same,subst_pull,subst_cell]
  exact (entry v hi hj).eqTrans ((qmul_congr (.eqRefl _) (SpreadMatrixTrace.read u hi hj)).eqTrans
    (entry g hi hj).eqSymm)

#print axioms preserves

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceScale
