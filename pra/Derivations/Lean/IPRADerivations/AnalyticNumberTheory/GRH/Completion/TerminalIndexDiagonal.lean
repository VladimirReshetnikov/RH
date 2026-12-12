import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexBorder

/-! Check the auxiliary rows directly on the same raw polynomial
matrix used for the selected minor. No equalities of determinants
are required as input. -/

set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalHorner (evaluate horner_canonical)
open GaussianRationalMonicReduction (evaluate_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianScalarDeterminant (evaluated_lookup)
open RationalGaussianEmbedding (scalarOne)
open RationalPolynomialDeterminantTermsGaussianEmbedding (table_cell)
open TerminalCrossScalar (rows)
open TerminalIndexedMatrix (same sameRow)
open TerminalLocalRemainder (iterate)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def corner (A i d Z z : PTm n) :=
  zerosBefore (tableAt A (succ i) d z) i ⋏ cell (tableAt A (succ i) d z) i i ≐ evaluate Z z

def pivot (A i d Z : PTm n) : Fm PTm n := .all
  (corner (Syn.shift A) (Syn.shift i) (Syn.shift d) (Syn.shift Z) (var 0))

def borders (A k d Z u : PTm n) : Fm PTm n := .all (lt (var 0) (Syn.shift u) ⟶
  pivot (Syn.shift A) (Syn.shift k+var 0) (Syn.shift d) (Syn.shift Z))

private theorem leading_cells (A m d z : PTm n) :
    Γ ⊢[PRAAx] same (tableAt A (succ m) d z) (tableAt A m d z) m := by
  unfold same sameRow
  ipra_enter [hi,hj] using [subst_tableAt]
  have a := lt_of_lt_of_le hi (le_succ_self _)
  have b := lt_of_lt_of_le hj (le_succ_self _)
  exact (evaluated_lookup _ _ _ _ _ a b).eqTrans ((evaluate_congr (table_cell _ _ _ _ _ a b)
    (.eqRefl _)).eqTrans ((evaluate_congr (table_cell _ _ _ _ _ hi hj) (.eqRefl _)).eqSymm.eqTrans
      (evaluated_lookup _ _ _ _ _ hi hj).eqSymm))

private theorem measured (A m d Z z : PTm n) (h : Γ ⊢[PRAAx] corner A m d Z z) :
    Γ ⊢[PRAAx] GaussianRationalHorner.qmul (evaluate (raw A m d) z) (evaluate Z z) ≐
      evaluate (raw A (succ m) d) z := by
  have a := border _ _ _ _ (leading_cells A m d z) h.andE₁ h.andE₂ (horner_canonical _ _ _)
  exact (qmul_congr (raw_at A m d z) (.eqRefl _)).eqTrans (a.eqTrans (raw_at A (succ m) d z).eqSymm)

private theorem increments (A k d Z j : PTm n) (h : Γ ⊢[PRAAx] pivot A (k+j) d Z) :
    Γ ⊢[PRAAx] multiplies (raw A (k+j) d) Z (raw A (k+succ j) d) := by
  ipra_rw [add_succ k j] using [subst_multiplies,subst_raw]
  unfold multiplies
  ipra_enter using [subst_raw]
  simpa only [Syn.shift,PTm.subst_add] using measured _ _ _ _ _ h.allOpen

theorem extensions_of_borders (A k d Z u : PTm n) (h : Γ ⊢[PRAAx] borders A k d Z u) :
    Γ ⊢[PRAAx] extensions A k d Z u := by
  unfold extensions
  apply Prf.allI
  apply Prf.impI
  exact increments _ _ _ _ _ (h.allOpen.wk.impE Prf.hyp0)

theorem enlarged (F m A k d U Z t l : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hk : Γ ⊢[PRAAx] le k l)
    (hz : Γ ⊢[PRAAx] length Z ≐ succ t) (hu : Γ ⊢[PRAAx] represents (rows F m) m U Z t)
    (e : Γ ⊢[PRAAx] borders A k d Z (monus l k)) :
    Γ ⊢[PRAAx] paired (rows F m) (TerminalCrossScalar.scalar F m A l d) (TerminalCrossScalar.scalar F m A k d)
      (iterate (rows F m) U m scalarOne (monus l k)) m :=
  enlargement F m A k d U Z t l hm hk hz hu (extensions_of_borders _ _ _ _ _ e)

#print axioms extensions_of_borders
#print axioms enlarged

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
