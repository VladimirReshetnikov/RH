import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeUntwisted
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalTraceDual
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalInverseUnit

/-! A polynomial recovered from the first column of a nonsingular
Hankel moment matrix acts as one. Reversal from ascending trace
indices to descending polynomial coefficients occurs twice. -/

set_option autoImplicit false
set_option maxHeartbeats 95000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMoments

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMultiplicationMatrix (slot slot_range slot_complement)
open GaussianRationalMonicReduction (singleton_lookup)
open GaussianScalarColumnSelection (cell_congr)
open RationalGaussianEmbedding (embed_congr scalarOne)
open TerminalCrossScalar (rows row_at)
open TerminalIndexedAction (action)
open TerminalIndexedColumn (first equal at_first restrict)
open TerminalIndexedCompanion (unit unit_column)
open TerminalIndexedMatrix (lift trans symm get)
open TerminalIndexedReadback (first_cell)
open TerminalLatticeUntwisted (isOne)
open TerminalLocalConstant (constant)
open TerminalTraceDual (dual recover_at inverse)
open TerminalTraceRecovery (matrix moments nonsingular)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem fixed (F T P m i : PTm n) (rank : Γ ⊢[PRAAx] nonsingular T m)
    (h : Γ ⊢[PRAAx] first (moments T P m) (matrix T m) m)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (action F (rows P m) m) i zero ≐ cell (lift (unit m) m) i zero := by
  have hs := slot_range m i hi
  have hm := le_trans (Common.one_le_succ _) hi
  have eq := cell_congr (Γ := Γ) (.eqRefl (action F (rows P m) m)) (slot_complement m i hi) (.eqRefl zero)
  have q := eq.eqSymm.eqTrans (first_cell F (rows P m) m (slot m i) hs)
  have read := (Foundations.SequenceComposition.entry_congr (row_at P m (slot m i) hs)
    (.eqRefl zero)).eqTrans (singleton_lookup _)
  have r := q.eqTrans (embed_congr read)
  have pp := r.eqTrans (recover_at T P m (slot m i) rank hs).eqSymm
  have cc := cell_congr (.eqRefl (TerminalIndexedMatrix.mul (dual T m) (moments T P m) m))
    (slot_complement m i hi) (.eqRefl zero)
  have yy := pp.eqTrans cc
  have a := at_first (TerminalIndexedColumn.compose (dual T m) h) hi
  have k := yy.eqTrans a
  have w := k.eqTrans (get (inverse T m rank) hi hm)
  exact w.eqTrans (TerminalIndexedColumn.get (unit_column m zero hm) hi).eqSymm

theorem unit_of_moments (F T P m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (rank : Γ ⊢[PRAAx] nonsingular T m)
    (h : Γ ⊢[PRAAx] first (moments T P m) (matrix T m) m) :
    Γ ⊢[PRAAx] isOne F (rows P m) m := by
  have e : Γ ⊢[PRAAx] first (action F (rows P m) m) (lift (unit m) m) m := by
    unfold first equal
    ipra_enter [hi] with [rank,h]
    exact fixed _ _ _ _ _ rank h hi
  have c := TerminalLatticeNeutral.constant_one F m hm
  have a := TerminalInverseUnit.identity F (rows P m) m e
  have b := TerminalInverseUnit.identity F (constant scalarOne m) m (restrict c)
  have d := symm b
  have f := trans a d
  have y := trans f c
  exact y

#print axioms unit_of_moments

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMoments
