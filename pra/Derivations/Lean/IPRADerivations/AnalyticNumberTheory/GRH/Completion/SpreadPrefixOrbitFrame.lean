import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadActionTests

/-! Include the first m columns in a d-column translate by the rectangular identity. Its kernel is trivial, including when the prefix is empty. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPrefixOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (table subst_table table_length table_row_length table_lookup delta subst_delta)
open GaussianRationalHorner (qmul)
open GaussianRationalRowElimination (shape rowDot dotBody dot_body_at nullRows null_at subst_nullRows)
open GaussianRationalRankNullityCriterion (rank rank_bound reader reader_at zeroVector zero_nonzero_absurd)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianTranslatedNonconstant (recode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def body : PTm 3 := delta (var 0) (var 1)
def inclusion (d m : PTm n) := table body d m zero
ipra_subst inclusion

theorem shape_inclusion (d m : PTm n) : Γ ⊢[PRAAx] shape (inclusion d m) d m := by
  unfold inclusion
  refine .andI (table_length _ _ _ _) ?_
  ipra_enter [hi] using [subst_table]
  exact table_row_length _ _ _ _ _ hi

theorem at_entry (d m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (inclusion d m) i j ≐ delta i j := by
  refine (table_lookup body d m zero i j hi hj).eqTrans ?_
  ipra_eval [body,subst_delta]

theorem term_delta (j k v : PTm n) :
    Γ ⊢[PRAAx] inst2 (GaussianRationalMatrixFiniteSums.deltaBody reader) k (pairT j v) ≐
      qmul (delta j k) (entry v k) := by
  simpa only [reader_at] using GaussianRationalMatrixFiniteSums.delta_body_at (Γ := Γ) reader j k v

theorem coordinate (d m x i : PTm n) (h : Γ ⊢[PRAAx] le m d) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] rowDot (inclusion d m) m x i ≐ recode (entry x i) := by
  refine (GaussianRationalFiniteSum.sum_congr_bounded dotBody (GaussianRationalMatrixFiniteSums.deltaBody reader) m _ (pairT i x) ?_).eqTrans
    (by simpa only [GaussianRationalMatrixFiniteSums.deltaSum,reader_at] using GaussianRationalMatrixFiniteSums.sum_delta (Γ := Γ) reader _ i x hi)
  ipra_enter [hj] with [h,hi] using [subst_inclusion]
  exact (dot_body_at _ _ _ _).eqTrans ((qmul_congr (at_entry _ _ _ _ (le_trans hi h) hj) (.eqRefl _)).eqTrans
    (term_delta _ _ _).eqSymm)

theorem trivial (d m x : PTm n) (h : Γ ⊢[PRAAx] le m d)
    (a : Γ ⊢[PRAAx] nullRows (inclusion d m) d m x) :
    Γ ⊢[PRAAx] zeroVector x m := by
  unfold zeroVector
  ipra_enter [hi] with [h,a] using [subst_inclusion,subst_nullRows]
  exact (coordinate _ _ _ _ h hi).eqSymm.eqTrans (null_at _ _ _ _ _ a (le_trans hi h))

theorem full (d m : PTm n) (h : Γ ⊢[PRAAx] le m d) :
    Γ ⊢[PRAAx] rank (inclusion d m) d m ≐ m := by
  refine .orE (lt_or_eq_of_le (rank_bound _ _ _)) ?_ Prf.hyp0
  have bad := GaussianRationalAnnihilatorVector.vector_correct _ _ _
    (.andI (shape_inclusion (Γ := Γ) d m).wk Prf.hyp0)
  exact .botE _ (zero_nonzero_absurd _ _ (trivial _ _ _ h.wk bad.andE₂.andE₂) bad.andE₂.andE₁)

#print axioms shape_inclusion
#print axioms at_entry
#print axioms term_delta
#print axioms coordinate
#print axioms trivial
#print axioms full

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPrefixOrbit
