import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearHomogeneousSite

/-! Each component of the transposed assignment is a sum over the
slot variables, retaining the specified site and row. -/

set_option autoImplicit false
set_option maxHeartbeats 430000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def siteData (Y G C m N a c y : PTm n) :=
  pairT (pairT (pairT Y G) (pairT C m)) (pairT (pairT N a) (pairT c y))
ipra_subst siteData

def siteBody : PTm 2 :=
  let u := fstT (fstT (var 1))
  let v := sndT (fstT (var 1))
  let w := fstT (sndT (var 1))
  let z := sndT (sndT (var 1))
  qmul (siteWeight (fstT u) (sndT u) (fstT v) (sndT v) (fstT w) (var 0)
    (sndT w) (fstT z)) (entry (sndT z) (var 0))

theorem site_body_at (Y G C m N a c y i : PTm n) :
    Γ ⊢[PRAAx] inst2 siteBody i (siteData Y G C m N a c y) ≐
      qmul (siteWeight Y G C m N i a c) (entry y i) := by
  have u := (fst_pair (Γ := Γ) (pairT (pairT Y G) (pairT C m)) (pairT (pairT N a) (pairT c y))).fstE
  have v := (fst_pair (Γ := Γ) (pairT (pairT Y G) (pairT C m)) (pairT (pairT N a) (pairT c y))).sndE
  have w := (snd_pair (Γ := Γ) (pairT (pairT Y G) (pairT C m)) (pairT (pairT N a) (pairT c y))).fstE
  have z := (snd_pair (Γ := Γ) (pairT (pairT Y G) (pairT C m)) (pairT (pairT N a) (pairT c y))).sndE
  simp only [siteBody,siteData,inst2,subst_siteWeight,subst_qmul,subst_entry,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  refine qmul_congr ?_ (Foundations.SequenceComposition.entry_congr z.sndE (.eqRefl _))
  ipra_congr (siteWeight (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
    with [u.fstE,u.sndE,v.fstE,v.sndE,w.fstE,.eqRefl i,w.sndE,z.fstE] using [subst_siteWeight]

def siteContraction (Y G C m Q N a c y : PTm n) :=
  GaussianRationalFiniteSum.sum siteBody (slotCount Q N) (siteData Y G C m N a c y)
ipra_subst siteContraction [GaussianRationalFiniteSum.subst_sum,subst_siteData,subst_slotCount]

theorem transpose_contraction (Y G C m Q N a c y : PTm n)
    (ha : Γ ⊢[PRAAx] lt a m) (hc : Γ ⊢[PRAAx] lt c (Q*N)) :
    let w := linearApply (directionTranspose Y G C m Q N) y (slotCount Q N) (volume Q N m)
    Γ ⊢[PRAAx] entry w (c*m+a) ≐ siteContraction Y G C m Q N a c y := by
  have hu : Γ ⊢[PRAAx] lt (c*m+a) (volume Q N m) := Order.mul_add_lt_mul hc ha
  refine (linear_apply_at _ _ _ _ _ hu).eqTrans ?_
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] with [ha,hu] using [subst_siteData,subst_linearData,subst_slotCount,
    subst_volume,subst_directionTranspose]
  refine (transpose_term _ _ _ _ _ _ _ hu hi).eqTrans ?_
  exact (qmul_congr (transpose_site_weight _ _ _ _ _ _ _ _ _ hi ha) (.eqRefl _)).eqTrans
    (site_body_at _ _ _ _ _ _ _ _ _).eqSymm

#print axioms site_body_at
#print axioms transpose_contraction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
