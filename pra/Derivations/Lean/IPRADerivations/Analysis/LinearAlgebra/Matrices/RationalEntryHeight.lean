import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianReferenceHeight
import IPRADerivations.Analysis.RationalArithmetic.Spans.Membership.RationalRowSpanGaussianEmbedding

/-! # A computed integer bound on every entry of a rational rectangle

Compute a bound on the embedded matrix, then read each original
rational entry. No shape assumption on the input code is required. -/

set_option autoImplicit false
set_option maxHeartbeats 340000

namespace LeanProofs.IPRA.Analysis.RationalEntryHeight

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram (cap cap_at subst_cap)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open RationalGaussianEmbedding (embed)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup subst_matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def height (A m k : PTm n) := cap (matrix A m k) m k

ipra_subst height [subst_matrix]

theorem entry (A m k : PTm n) {i j : PTm n} (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] bounded (embed (cell A i j)) (height A m k) one :=
  bound_congr (matrix_lookup _ _ _ _ _ hi hj) (.eqRefl _) (.eqRefl _) (cap_at _ _ _ _ _ hi hj)

theorem all_entries (A m k : PTm n) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift k)) ⟶
        bounded (embed (cell (Syn.shift (Syn.shift A)) (var 1) (var 0)))
          (Syn.shift (Syn.shift (height A m k))) one)) := by
  ipra_enter [hi,hj] using [subst_height,subst_cell]
  exact entry _ _ _ hi hj

#print axioms entry
#print axioms all_entries

end LeanProofs.IPRA.Analysis.RationalEntryHeight
