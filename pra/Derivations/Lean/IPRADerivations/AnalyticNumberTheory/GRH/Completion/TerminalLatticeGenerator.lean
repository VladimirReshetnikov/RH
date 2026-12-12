import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeTransfer
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexedSolver

/-! For every basis vector eₖ in the monic quotient choose its polynomial
using the actual inverse-column readback. Multiplication by that polynomial
sends 1 to eₖ and commutes with every other multiplier. This transports a
single column even if the tested element generates only a proper subalgebra. -/

set_option autoImplicit false
set_option maxHeartbeats 310000
set_option maxRecDepth 7600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSpan

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open RationalGaussianEmbedding (embed_congr)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open TerminalCrossScalar (rows subst_rows)
open TerminalIndexedAction (action subst_action)
open TerminalIndexedColumn (equal get at_first compose_at)
open TerminalIndexedCompanion (unit identity subst_unit)
open TerminalIndexedMatrix (lift same mul)
open TerminalInverseColumn (read first_column)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def axisBody : PTm 3 := cell (unit (fstT (var 2))) (var 0) (sndT (var 2))
def axis (m k : PTm n) := table axisBody m m (pairT m k)
def monomial (m k : PTm n) := rows (read (axis m k) m) m
def translator (F m k : PTm n) := action F (monomial m k) m

ipra_subst axis
ipra_subst monomial [subst_rows,TerminalInverseColumn.subst_read,subst_axis]
ipra_subst translator [subst_action,subst_monomial]

private theorem axis_at (m k i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (axis m k) i zero ≐ cell (unit m) i k := by
  refine (table_lookup axisBody m m _ i zero hi (le_trans (Common.one_le_succ i) hi)).eqTrans ?_
  ipra_eval [axisBody]

theorem origin (F m k : PTm n) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] equal (translator F m k) (lift (unit m) m) m zero k := by
  unfold equal
  ipra_enter [hi] with [hk] using [subst_translator,subst_unit]
  ipra_scope i sh Δ shifting [F,m,k]
  have t := first_column (Γ := Δ) F' (axis m' k') m'
  have hm := le_trans (Common.one_le_succ i) hi
  exact (at_first t hi).eqTrans ((matrix_lookup _ _ _ _ _ hi hm).eqTrans
    ((embed_congr (axis_at m' k' i hi)).eqTrans (matrix_lookup _ _ _ _ _ hi hk).eqSymm))

theorem translate (F G A m i k : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hk : Γ ⊢[PRAAx] lt k m)
    (h : Γ ⊢[PRAAx] same (lift A m) (action F G m) m) :
    Γ ⊢[PRAAx] cell (mul (translator F m k) (action F G m) m) i zero ≐ cell (lift A m) i k := by
  have hm := le_trans (Common.one_le_succ i) hi
  have a := TerminalIndexedMatrix.get (TerminalIndexSplit.commute F (monomial m k) G m) hi hm
  have b := compose_at (action F G m) (origin F m k hk) hi hm hk
  have c := TerminalIndexedMatrix.compose h (TerminalIndexedMatrix.refl (lift (unit m) m) m)
  exact (a.eqTrans b).eqTrans ((TerminalIndexedMatrix.get c hi hk).eqSymm.eqTrans
    (identity _ _ _ _ hi hk))

#print axioms origin
#print axioms translate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSpan
