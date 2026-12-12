import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassIncidence

/-! Two telescoping identities for the incidence matrix. The first
counts rows within the current block. The second gives the running
Gram sum for every completed set of vertices. -/

set_option autoImplicit false
set_option maxHeartbeats 145000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic

open_ipra
open LeanProofs.IPRA.Analysis

open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianRationalHorner (qmul subst_qmul qadd subst_qadd qzero subst_qzero)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr qmul_zero_left)
open GaussianRationalConjugation (point point_congr point_embed)
open SourceCoefficientReductionSignedScalar (signed signed_zero signed_congr signed_congr_parts
  signed_mul signed_add signed_canonical subst_signed)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at gram subst_gram)
open SpreadMatrixTrace (same subst_same)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b m p i j k t : PTm n}

/-- Partial product sum of the first t rows in block k, for t ≤ k. -/
def subtotal (k t i j : PTm n) :=
  signed (t*(eqb i k*eqb j k)+eqb i j*before i t)
    (eqb i k*before j t+before i t*eqb j k)

/-- Product sum after k complete blocks. -/
def potential (k i j : PTm n) :=
  signed (k*(eqb i j*before i k)) (before i k*before j k)

/-- The inner sum stops changing once the smaller vertex reaches k. -/
def panel (k t i j : PTm n) := sel (before t k) (subtotal k t i j) (subtotal k k i j)

ipra_subst subtotal [subst_before,subst_signed]
ipra_subst potential [subst_before,subst_signed]
ipra_subst panel [sel,subst_before,subst_subtotal]

theorem panel_exact (i j : PTm n) (h : Γ ⊢[PRAAx] le t k) :
    Γ ⊢[PRAAx] panel k t i j ≐ subtotal k t i j := by
  ipra_rcases lt_or_eq_of_le h as u | e
  · exact sel_one (entered u)
  · ipra_rw [e] using [subst_panel,subst_subtotal]
    exact sel_zero (later (le_refl k))

theorem panel_full (i j : PTm n) (h : Γ ⊢[PRAAx] le k t) :
    Γ ⊢[PRAAx] panel k t i j ≐ subtotal k k i j :=
  sel_zero (later h)

theorem panel_zero (k i j : PTm n) : Γ ⊢[PRAAx] panel k zero i j ≐ qzero := by
  refine (panel_exact _ _ (zero_le _)).eqTrans (Prf.eqTrans ?_ signed_zero)
  unfold subtotal
  ipra_rw [later (zero_le i),later (zero_le j)] using [subst_signed]
  exact signed_congr (by ipra_ring)

theorem panel_live (i j : PTm n) (u : Γ ⊢[PRAAx] lt t k) :
    Γ ⊢[PRAAx] qadd (panel k t i j) (qmul (point (edge k t i)) (edge k t j)) ≐
      panel k (succ t) i j := by
  refine (qadd_congr (panel_exact _ _ (le_of_lt u)) (product _ _ _ _ u)).eqTrans
    ((signed_add _ _ _ _).eqTrans (Prf.eqTrans ?_ (panel_exact _ _ u).eqSymm))
  unfold subtotal
  ipra_rw [update i t,update j t] using [subst_signed]
  exact signed_congr (by ipra_lc -natEq (coincident (Γ := Γ) i j t))

theorem panel_step (k t i j : PTm n) :
    Γ ⊢[PRAAx] qadd (panel k t i j) (qmul (point (edge k t i)) (edge k t j)) ≐
      panel k (succ t) i j := by
  ipra_rcases lt_or_le t k as h | h
  · exact panel_live _ _ h
  · have g : _ ⊢[PRAAx] edge k t i ≐ qzero := sel_zero (later h)
    refine (qadd_congr (panel_full _ _ h) ((qmul_congr ((point_congr g).eqTrans
      GaussianRationalConjugation.point_zero) (.eqRefl _)).eqTrans (qmul_zero_left _))).eqTrans ?_
    exact (GaussianReciprocalHorner.qadd_zero_right _ (signed_canonical _ _)).eqTrans
      (panel_full _ _ (le_trans h (le_succ_self _))).eqSymm

theorem initial (i j : PTm n) : Γ ⊢[PRAAx] potential zero i j ≐ qzero := by
  unfold potential
  ipra_rw [later (zero_le i),later (zero_le j)] using [subst_signed]
  exact (signed_congr (by ipra_ring)).eqTrans signed_zero

theorem advance (k i j : PTm n) :
    Γ ⊢[PRAAx] qadd (potential k i j) (subtotal k k i j) ≐ potential (succ k) i j := by
  refine (signed_add _ _ _ _).eqTrans ?_
  unfold potential
  ipra_rw [update i k,update j k] using [subst_signed]
  exact signed_congr (by ipra_lc -𝔞 (succ k)*natEq (coincident (Γ := Γ) i j k))

#print axioms panel_step
#print axioms advance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic
