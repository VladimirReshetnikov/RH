import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceEuler

/-! Transfer the Euler rank test from the original integer
coefficient list to the normalized list recovered on the grid. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource

open_ipra
open LeanProofs.IPRA.Analysis
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open TerminalLatticeCyclic (normalized subst_normalized)
open TerminalCrossScalar (rows shaped)
open TerminalIndexedAction (action)
open TerminalInverseColumn (represented)
open TerminalEulerRows (element shape)
open TerminalIndexedMatrix (lift)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem euler_action (F m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] action (rows (normalized F m) m) (element (normalized F m) m) m ≐
      action (rows F m) (element F m) m := by
  unfold action
  ipra_rw [normalized_rows F m,euler_element F m hm]

theorem euler_matrix (F m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] lift (TerminalEulerRank.matrix (normalized F m) m) m ≐
      lift (TerminalEulerRank.matrix F m) m := by
  apply equal_matrix
  unfold embeddedEqual embeddedLine
  ipra_enter [hi,hj] with [hm] using [TerminalEulerRank.subst_matrix,subst_normalized]
  ipra_scope [i,j] sh Δ shifting [F,m]
  have a := represented _ _ _ hm (shaped (normalized F' m') _) (shape (normalized F' m') _)
  have b := represented _ _ _ hm (shaped F' _) (shape F' _)
  have e := GaussianScalarColumnSelection.cell_congr (euler_action F' m' hm) (.eqRefl i) (.eqRefl j)
  exact (matrix_lookup _ _ _ _ _ hi hj).eqSymm.eqTrans
    ((TerminalIndexedMatrix.get a hi hj).eqTrans (e.eqTrans
      ((TerminalIndexedMatrix.get b hi hj).eqSymm.eqTrans (matrix_lookup _ _ _ _ _ hi hj))))

theorem normalized_rank (F m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m) : Γ ⊢[PRAAx] TerminalEulerRank.test (normalized F m) m := by
  unfold TerminalEulerRank.test TerminalInverseColumn.regular
  ipra_rw [euler_matrix F m hm]
  exact rank

theorem normalized_input (F m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (int : Γ ⊢[PRAAx] integers F m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m) :
    Γ ⊢[PRAAx] le one m ⋏ integers (normalized F m) m ⋏ TerminalEulerRank.test (normalized F m) m :=
  .andI hm (.andI (normalized_integers _ _ int) (normalized_rank _ _ hm rank))

#print axioms euler_action
#print axioms euler_matrix
#print axioms normalized_rank
#print axioms normalized_input

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource
