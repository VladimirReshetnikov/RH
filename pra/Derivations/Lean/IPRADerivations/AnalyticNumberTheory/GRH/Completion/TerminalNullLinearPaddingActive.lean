import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearPaddingZero

/-! Separate the site and row tests in each active column. -/

set_option autoImplicit false
set_option maxHeartbeats 590000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (pair_fst pair_snd)
open GaussianRationalHorner (qmul qzero subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qmul_zero_right)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul_canonical canonical canonical_congr subst_qzero)
open GaussianRationalFiberVandermonde (delta subst_delta)
open GaussianRationalMatrixFiniteSums (scalarDot subst_scalarDot sum_delta_canonical delta_body_at)
open GaussianRationalRowIndependence (transpose subst_transpose)
open GaussianReciprocalHorner (qmul_associative)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def activeValue (Y G C N r h k b a y : PTm n) :=
  qmul (qmul (cell (entry C r) h b)
    (scalarDot (entry Y r) (transpose (cell G r h) h h) h a k))
    (entry y (columnSlot N r h k b))
ipra_subst activeValue [subst_qmul,subst_entry,subst_cell,subst_columnSlot,subst_scalarDot,subst_transpose]

theorem active_value (Y G C m N r h k t a y : PTm n)
    (hh : Γ ⊢[PRAAx] lt h N) (hk : Γ ⊢[PRAAx] lt k h)
    (ht : Γ ⊢[PRAAx] lt t N) (ha : Γ ⊢[PRAAx] lt a m) :
    let i := columnSlot N r h k t
    Γ ⊢[PRAAx] qmul (linearWeight Y G C m N i a) (entry y i) ≐
      activeValue Y G C N r h k t a y := by
  intro i
  have idx := slot_indices N r h k t hh hk ht
  unfold activeValue
  refine qmul_congr ?_ (.eqRefl _)
  dsimp only [linearWeight]
  ipra_rw [idx.andE₁,idx.andE₂.andE₁,idx.andE₂.andE₂.andE₁,idx.andE₂.andE₂.andE₂] using
    [subst_cell,subst_entry,subst_newDirections,subst_qmul]
  exact qmul_congr (.eqRefl _) (new_direction_at _ _ _ _ _ _ ha hk)

private theorem delta_change (x y c : PTm n) (e : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] delta x c ≐ delta y c := by
  ipra_rw [e] using [subst_delta]

private theorem active_change (Y G C N r h k b t a y : PTm n) (e : Γ ⊢[PRAAx] b ≐ t) :
    Γ ⊢[PRAAx] activeValue Y G C N r h k t a y ≐ activeValue Y G C N r h k b a y := by
  ipra_rw [e] using [subst_activeValue]

theorem active_term (Y G C m N r s h k b t a y : PTm n)
    (hh : Γ ⊢[PRAAx] lt h N) (hk : Γ ⊢[PRAAx] lt k h) (hb : Γ ⊢[PRAAx] lt b N)
    (ht : Γ ⊢[PRAAx] lt t N) (ha : Γ ⊢[PRAAx] lt a m) :
    Γ ⊢[PRAAx] inst2 siteBody (columnSlot N r h k t) (siteData Y G C m N a (s*N+b) y) ≐
      qmul (delta b t) (qmul (delta r s) (activeValue Y G C N r h k b a y)) := by
  have idx := slot_indices N r h k t hh hk ht
  have e := congrAdd (congrMul idx.andE₁ (.eqRefl N)) idx.andE₂.andE₂.andE₂
  refine (site_body_at _ _ _ _ _ _ _ _ _).eqTrans ?_
  unfold siteWeight
  refine (qmul_associative _ _ _).eqTrans ?_
  refine (qmul_congr (delta_change _ _ _ e) (.eqRefl _)).eqTrans ?_
  refine source_address_weight r s N b t _ _ hb ht (.impI ?_)
  exact (active_value Y G C m N r h k t a y hh.wk hk.wk ht.wk ha.wk).eqTrans
    (active_change _ _ _ _ _ _ _ _ _ _ _ Prf.hyp0)

#print axioms active_value
#print axioms active_term

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
