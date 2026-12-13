import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalReferenceGramFilled

/-! Stack the original class coordinates before applying the
filling map. The row numbering uses the same block order as
the final value table. -/

set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open GaussianRationalRowElimination (shape rowDot nullRows null_at subst_shape subst_nullRows subst_dotData dot_body_at)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianScalarColumnSelection (cell_congr)
open private dimensions from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalReferenceGramFilled
open private row_index_lt from IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceShortNorm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def readCell (X N t j : PTm n) := cell (entry X (quo t N)) (rem t N) j
def readBody : PTm 3 := readCell (fstT (var 2)) (sndT (var 2)) (var 0) (var 1)
def coordinates (X c N k : PTm n) := table readBody (N*c) k (pairT X N)

ipra_subst readCell [subst_cell,subst_entry]
ipra_subst coordinates [subst_table]

theorem coordinate_shape (X c N k : PTm n) :
    Γ ⊢[PRAAx] shape (coordinates X c N k) (N*c) k :=
  dimensions _ _ _ _

theorem coordinate_at (X c N k t j : PTm n) (ht : Γ ⊢[PRAAx] lt t (N*c)) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (coordinates X c N k) t j ≐ readCell X N t j := by
  refine (table_lookup readBody _ _ (pairT X N) t j ht hj).eqTrans ?_
  ipra_eval [readBody]

theorem coordinate_dot (X c N k t v : PTm n) (ht : Γ ⊢[PRAAx] lt t (N*c)) :
    Γ ⊢[PRAAx] rowDot (coordinates X c N k) k v t ≐
      rowDot (entry X (quo t N)) k v (rem t N) := by
  unfold rowDot
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] with [ht] using [subst_dotData,subst_coordinates,subst_entry]
  exact (dot_body_at _ _ _ _).eqTrans
    ((qmul_congr (coordinate_at _ _ _ _ _ _ ht hj) (.eqRefl _)).eqTrans
      (dot_body_at _ _ _ _).eqSymm)

theorem class_null (X c N k v p : PTm n) (hn : Γ ⊢[PRAAx] le one N)
    (hp : Γ ⊢[PRAAx] lt p c) (h : Γ ⊢[PRAAx] nullRows (coordinates X c N k) (N*c) k v) :
    Γ ⊢[PRAAx] nullRows (entry X p) N k v := by
  unfold nullRows
  ipra_enter [hi] with [hn,hp,h] using [subst_nullRows,subst_coordinates,subst_entry]
  ipra_scope i sh Δ shifting [X,c,N,k,v,p]
  have ht := row_index_lt N' c' p' i hp hi
  have eq := (coordinate_dot X' c' N' k' _ v' ht).eqSymm.eqTrans (null_at _ _ _ _ _ h ht)
  have a := div_mod_unique_at (Common.pos_of_one_le hn) (.eqRefl (N'*p'+i)) hi
  ipra_rw [a.andE₁,a.andE₂] at eq
  exact eq

#print axioms coordinate_shape
#print axioms coordinate_at
#print axioms coordinate_dot
#print axioms class_null

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram
