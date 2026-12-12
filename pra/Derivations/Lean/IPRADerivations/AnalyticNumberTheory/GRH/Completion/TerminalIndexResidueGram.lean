import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexResidueDot

/-! Respect congruence on each rectangular input to a crossed Gram.
In particular the individual entries may be reduced before forming
the determinant or applying the local basis changes. -/

set_option autoImplicit false
set_option maxHeartbeats 280000
set_option maxRecDepth 7600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexResidues

open_ipra
open LeanProofs.IPRA.Analysis
open RationalPolynomialDeterminantTermsGaussianEmbedding (embeddedTable table_cell subst_embeddedTable)
open TerminalCorrectedGram (Data)
open TerminalCrossGram (gram subst_gram)
open TerminalIndexSplit (changed)
open TerminalIndexedAction (action)
open TerminalIndexedMatrix (same)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem gram_entries (F m P Q A B d h k : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (x : Γ ⊢[PRAAx] entries F m P A d h k) (y : Γ ⊢[PRAAx] entries F m Q B d h k) :
    Γ ⊢[PRAAx] matrix F m (embeddedTable (gram P Q d h k) k (d+d))
      (embeddedTable (gram A B d h k) k (d+d)) (d+d) k k := by
  unfold matrix row
  ipra_enter [hi,hj] with [hm,x,y] using [subst_reduce,subst_entries,subst_gram,subst_embeddedTable]
  exact (congr (table_cell _ _ _ _ _ hi hj) (.eqRefl _)).eqTrans
    ((gram_entry _ _ _ _ _ _ _ _ _ _ _ hm x y hi hj).eqTrans
      (congr (table_cell _ _ _ _ _ hi hj) (.eqRefl _)).eqSymm)

theorem gram_actions (a : Data n) (P Q A B : PTm n) (hm : Γ ⊢[PRAAx] le one a.degree)
    (x : Γ ⊢[PRAAx] entries a.F a.degree P A a.entryDegree a.rowCount a.columnCount)
    (y : Γ ⊢[PRAAx] entries a.F a.degree Q B a.entryDegree a.rowCount a.columnCount) :
    Γ ⊢[PRAAx] same (action a.F (changed a P Q).D a.degree) (action a.F (changed a A B).D a.degree)
      a.degree :=
  determinant_actions a.modulus a.degree (changed a P Q).pairing (changed a A B).pairing
    (a.entryDegree+a.entryDegree) a.columnCount hm (gram_entries _ _ _ _ _ _ _ _ _ hm x y)

#print axioms gram_entries
#print axioms gram_actions

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexResidues
