import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityTableSquare
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityPlucker

/-! Exact reading of the nested named rectangle. Both finite families query all cells at one common, explicitly computed precision. -/

set_option autoImplicit false
set_option maxHeartbeats 150000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityNested

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianFastValueCut (exponent subst_exponent)
open GaussianNamedFiniteSumFamily (body data finite observation term_at sample_at)
open GaussianRationalFiniteSum (sum)
open GaussianRationalFubini (columnFirst columnBody columnSumBody column_entry column_sum_at)
open TerminalVacuumJacobiSigmaParityBlock (blockF)
open TerminalVacuumJacobiSigmaParityTable (table params sliceF)
open TerminalVacuumJacobiSigmaParityRectangle (outer outer_at rectangleF rectangle)
open TerminalVacuumJacobiSigmaParityTableRow (matrix matrix_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def clock (N K j : PTm n) := exponent N (exponent K j)
ipra_subst clock [subst_exponent]

theorem after (N K j : PTm n) : Γ ⊢[PRAAx] le j (clock N K j) :=
  le_trans (le_add_right _ _) (le_add_right _ _)

theorem column (N u j x : PTm n) :
    Γ ⊢[PRAAx] sum (columnBody matrix) N (pairT u (pairT j x)) ≐
      finite blockF table j N (pairT u x) := by
  unfold finite
  apply GaussianRationalFiniteSum.sum_congr_bounded
  unfold GaussianRationalFiniteSum.termsEqual
  ipra_enter [_ht]
  ipra_scope t sh Δ
  have e := (column_entry (Γ := Δ) matrix t (sh u) (pairT (sh j) (sh x))).eqTrans
    (matrix_at _ _ _ _)
  simp only [GaussianRationalFubini.column_body_at] at e
  exact e.eqTrans (term_at blockF table t (sh j) (pairT (sh u) (sh x))).eqSymm

theorem read (N u j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (columnSumBody matrix) u (pairT N (pairT (exponent N j) x)) ≐
      inst2 (body sliceF outer) u (pairT j (pairT N x)) := by
  refine (column_sum_at _ _ _ _).eqTrans ((column N u (exponent N j) x).eqTrans ?_)
  refine (sample_at blockF table j N (pairT u x)).eqSymm.eqTrans ?_
  exact (congrAp2 sliceF (.eqRefl _) (outer_at u N x).eqSymm).eqTrans
    (term_at sliceF outer _ _ _).eqSymm

theorem nested (N K j x : PTm n) :
    Γ ⊢[PRAAx] columnFirst matrix N K (pairT (clock N K j) x) ≐
      ap2 rectangleF j (data K (pairT N x)) := by
  refine Prf.eqTrans ?_ (sample_at sliceF outer j K (pairT N x)).eqSymm
  unfold columnFirst observation finite clock
  apply GaussianRationalFiniteSum.sum_congr_bounded
  unfold GaussianRationalFiniteSum.termsEqual
  ipra_enter [_hu] using [subst_exponent]
  ipra_scope u sh Δ
  have e := read (Γ := Δ) (sh N) u (exponent (sh K) (sh j)) (sh x)
  simp only [GaussianRationalFubini.column_sum_body_at] at e
  exact e

#print axioms after
#print axioms column
#print axioms read
#print axioms nested

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityNested
