import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearHomogeneousFiber

/-! The transpose has a single contributing component for a fixed
slot. Only the test for the same site and row remains. -/

set_option autoImplicit false
set_option maxHeartbeats 1390000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul subst_qmul qmul_canonical canonical)
open GaussianRationalFiberVandermonde (delta subst_delta)
open GaussianRationalMatrixFiniteSums (sum_delta_canonical delta_body_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def siteWeight (Y G C m N i a c : PTm n) :=
  qmul (delta (slotSite N i*N+slotRow N i) c) (linearWeight Y G C m N i a)
ipra_subst siteWeight [subst_qmul,subst_delta,subst_slotSite,subst_slotRow,subst_linearWeight]

theorem incidence_site (Y G C m Q N i a t c : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (slotCount Q N)) (ha : Γ ⊢[PRAAx] lt a m) (ht : Γ ⊢[PRAAx] lt t m) :
    Γ ⊢[PRAAx] inst3 incidence t (c*m+a) (pairT (linearMatrix Y G C m Q N) i) ≐
      qmul (delta a t) (siteWeight Y G C m N i a c) := by
  have e := linear_matrix_at Y G C m Q N i t hi ht
  refine (incidence_at _ _ _ _).eqTrans ?_
  ipra_rw [e.fstE,e.sndE] using [subst_qmul,subst_delta]
  refine source_address_weight _ _ _ _ _ _ _ ha ht (.impI ?_)
  ipra_rw [(Prf.hyp0 : (a ≐ t) :: Γ ⊢[PRAAx] a ≐ t)] using [subst_linearWeight]

theorem transpose_site_weight (Y G C m Q N i a c : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (slotCount Q N)) (ha : Γ ⊢[PRAAx] lt a m) :
    Γ ⊢[PRAAx] transposeWeight (linearMatrix Y G C m Q N) m i (c*m+a) ≐
      siteWeight Y G C m N i a c := by
  let q := siteWeight Y G C m N i a c
  have can : Γ ⊢[PRAAx] canonical (inst2 (var 1) a q) := by
    simp only [inst2,Syn.subst_var,Matrix.cons_val_one]
    exact qmul_canonical _ _
  refine Prf.eqTrans ?_ ((sum_delta_canonical (var 1) m a q ha can).eqTrans ?_)
  · unfold q
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [ht] with [hi,ha] using [subst_pairT,subst_linearMatrix,subst_siteWeight,subst_slotCount]
    rw [← GaussianRationalFubini.column_body_at]
    refine (GaussianRationalFubini.column_entry _ _ _ _).eqTrans
      ((incidence_site _ _ _ _ _ _ _ _ _ _ hi ha ht).eqTrans ?_)
    refine Prf.eqTrans ?_ (delta_body_at _ _ _ _).eqSymm
    simp only [inst2,Syn.subst_var,Matrix.cons_val_one]
    exact .eqRefl _
  · simp only [inst2,Syn.subst_var,Matrix.cons_val_one]
    exact .eqRefl _

#print axioms incidence_site
#print axioms transpose_site_weight

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
