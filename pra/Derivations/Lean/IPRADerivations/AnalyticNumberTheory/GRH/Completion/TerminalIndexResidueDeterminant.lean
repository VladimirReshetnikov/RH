import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexResidueWord

/-! The complete runtime determinant respects reduction modulo a
positive-degree monic polynomial. The partial determinant invariant is
quantifier-free, including for a zero-dimensional square. -/

set_option autoImplicit false
set_option maxHeartbeats 295000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexResidues

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminant (determinant partialDeterminant subst_partialDeterminant
  prefix_zero prefix_length prefix_succ wordCode)
open GaussianPolynomialDeterminantTerms (tableShape subst_tableShape term_length)
open RationalPolynomialDeterminantTermsGaussianEmbedding (embeddedTable embedded_shape)
open TerminalIndexSplit (raw)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem partials (F m A B d k t : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (ha : Γ ⊢[PRAAx] tableShape A k d) (hb : Γ ⊢[PRAAx] tableShape B k d)
    (e : Γ ⊢[PRAAx] matrix F m A B d k k) :
    Γ ⊢[PRAAx] reduce F m (partialDeterminant A k d t) (k*d) ≐
      reduce F m (partialDeterminant B k d t) (k*d) := by
  ipra_induct_upto t using [subst_reduce,subst_partialDeterminant]
  · exact congr ((prefix_zero _ _ _).eqTrans (prefix_zero _ _ _).eqSymm) (.eqRefl _)
  · ipra_step [ih,_hi] with [hm,ha,hb,e] using [subst_reduce,subst_partialDeterminant,
      subst_tableShape,subst_matrix]
    ipra_scope i sh Δ shifting [F,m,A,B,d,k]
    have s := signed F' m' A' B' d' k' (wordCode k' i) hm ha hb e
    refine (congr (prefix_succ _ _ _ _) (.eqRefl _)).eqTrans
      (Prf.eqTrans ?_ (congr (prefix_succ _ _ _ _) (.eqRefl _)).eqSymm)
    exact plus hm (prefix_length _ _ _ _) (term_length _ _ _ _)
      (prefix_length _ _ _ _) (term_length _ _ _ _) ih s

theorem determinants (F m A B d k : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (ha : Γ ⊢[PRAAx] tableShape A k d) (hb : Γ ⊢[PRAAx] tableShape B k d)
    (e : Γ ⊢[PRAAx] matrix F m A B d k k) :
    Γ ⊢[PRAAx] reduce F m (determinant A k d) (k*d) ≐ reduce F m (determinant B k d) (k*d) :=
  partials _ _ _ _ _ _ _ hm ha hb e

theorem raw_determinants (F m A B d k : PTm n)
    (hm : Γ ⊢[PRAAx] le one m)
    (e : Γ ⊢[PRAAx] matrix F m (embeddedTable A k d) (embeddedTable B k d) d k k) :
    Γ ⊢[PRAAx] reduce F m (raw A k d) (k*d) ≐ reduce F m (raw B k d) (k*d) :=
  determinants _ _ _ _ _ _ hm (embedded_shape _ _ _) (embedded_shape _ _ _) e

#print axioms partials
#print axioms determinants
#print axioms raw_determinants

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexResidues
