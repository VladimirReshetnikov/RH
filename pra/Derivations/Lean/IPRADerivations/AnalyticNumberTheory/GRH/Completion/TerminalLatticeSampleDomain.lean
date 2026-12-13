import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleRank

/-! Use the same quotient domain for the Euler and corrected
multiplication matrices. Transport the Euler test back to the
original list, even if its entries have not been normalized. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalLatticeSource (integers euler_matrix)
open TerminalLatticeCyclic (normalized normalized_at)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open RationalGaussianEmbedding (embed embed_recode embed_congr)
open GaussianRationalHorner (qzero)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 1)}

variable (a : Data 1) (L r : PTm 1)

def fieldInput :=
  le one a.degree ⋏ integers a.generator a.degree ⋏
  (fixed a L r).fieldTest ⋏ neg (embed (entry a.generator (pred a.degree)) ≐ qzero)

theorem source_of_field (h : Γ ⊢[PRAAx] fieldInput a L r) : Γ ⊢[PRAAx] admissible a := by
  unfold fieldInput at h
  ipra_rcases h as ⟨hm,int,field,c⟩
  refine .andI hm (.andI int ?_)
  have hi : Γ ⊢[PRAAx] lt (pred a.degree) a.degree :=
    le_congr (RationalIntegerNormalization.positive_form hm) (.eqRefl _) (le_refl _)
  have v := (embed_congr (normalized_at a.generator a.degree _ hi)).eqTrans (embed_recode _)
  have hc : Γ ⊢[PRAAx] (fixed a L r).constantTest :=
    .impI (c.wk.impE (v.eqSymm.wk.eqTrans Prf.hyp0))
  have e : Γ ⊢[PRAAx] TerminalEulerRank.test (normalized a.generator a.degree) a.degree :=
    (fixed a L r).euler_of_domain hm field hc
  unfold TerminalEulerRank.test TerminalInverseColumn.regular
  ipra_rw [(euler_matrix a.generator a.degree hm).eqSymm]
  exact e

theorem ranks (B i j k : PTm 1) (h : Γ ⊢[PRAAx] fieldInput a L r)
    (e : Γ ⊢[PRAAx] detected (fixed a L r) B i j k) :
    Γ ⊢[PRAAx] admissible a ⋏ (fixed a L r).full r :=
  .andI (source_of_field a L r h)
    (full_of_three _ r B i j k h.andE₁ h.andE₂.andE₂.andE₁ e)

#print axioms source_of_field
#print axioms ranks

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
