import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGramPythagoras

/-! The energy of a component discarded by an orthogonal projection
is exactly the difference of the full and projected energies. -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramError

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul qadd canonical)
open GaussianRationalSyntheticDivision (qone subst_qone qadd_congr)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SpreadMatrixTrace (same tr diagonal_at chain pre post assoc reverse_product)
open SpreadOrthogonalProjector (gram adjoint)
open SpreadProjectionPairing (orthogonal)
open SpreadMatrixCompression (energy)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem one_tr (A d : PTm n) : Γ ⊢[PRAAx] qmul qone (tr A d) ≐ tr A d := by
  have h : Γ ⊢[PRAAx] canonical (tr A d) := sum_canonical _ _ _
  ipra_gauss_eq with [h]

private theorem diagonal (A B C d i : PTm n) (e : Γ ⊢[PRAAx] split A B C d)
    (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] relation qone qone (cell A i i) (cell B i i) (cell C i i) := by
  have r : Γ ⊢[PRAAx] splitRow A B C d i := by
    ipra_elim e at i with [hi] using [split,subst_splitRow]
  ipra_elim r at i with [hi] using [splitRow,subst_relation,subst_cell,subst_qone]

theorem trace_sum (A B C d : PTm n) (e : Γ ⊢[PRAAx] split A B C d) :
    Γ ⊢[PRAAx] qadd (tr A d) (tr B d) ≐ tr C d := by
  refine (qadd_congr (.eqRefl _) (one_tr _ _).eqSymm).eqTrans (Prf.eqTrans ?_ (one_tr _ _))
  unfold tr
  refine total _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [hi] with [e] using [subst_split,subst_qone]
  simp only [diagonal_at]
  exact diagonal _ _ _ _ _ e hi

def removed (P Y M d : PTm n) := residual Y (rightMap P Y M M d) M d

ipra_subst removed [subst_residual]

theorem energy_split (P Y M d : PTm n) (hp : Γ ⊢[PRAAx] orthogonal P M) :
    Γ ⊢[PRAAx] qadd (energy (rightMap P Y M M d) M d) (energy (removed P Y M d) M d) ≐ energy Y M d := by
  let A := rightMap P Y M M d
  let Z := adjoint Y M d
  have orth := orthogonal_columns P Y M d hp
  have left := chain (reverse_product P Y M M d) (pre Z d hp.andE₁)
  have g : Γ ⊢[PRAAx] same (gram A M d) (rightMap Z A d M d) d d :=
    chain orth (chain (post Y d left) (assoc Z P Y d M M d))
  exact trace_sum _ _ _ _ (orthogonal_split _ _ _ _ _ g orth)

#print axioms energy_split

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramError
