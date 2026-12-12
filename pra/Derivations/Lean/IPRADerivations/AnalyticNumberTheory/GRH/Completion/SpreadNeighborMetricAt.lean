import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborMetricProgram

/-! The actual metric test at one raw class. It suffices to
check the basis chain and the two diagonal bounds. The Gram
presentation and left inverse hold by construction at all ranks. -/

set_option autoImplicit false
set_option maxHeartbeats 160000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborMetricProgram.Chart

open_ipra
open LeanProofs.IPRA.Analysis
open SourceCoefficientReductionSignedScalar (signed)
open SpreadOrthogonalProjector (gram subst_gram)
open SpreadNeighborTraceFamily (Family)
open SpreadNeighborTraceFamily.Family (subst_width)
open SpreadNeighborTraceScale (scaled subst_scaled)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadNeighborRepeatedTrace (tiles)
open SpreadNeighborBasisVolume (chain subst_chain matrix transport)
open SpreadNeighborFiniteGroup (form metric subst_form)
open SpreadNeighborGramFrame (diagonal subst_diagonal subst_frame)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def bounds (K : Chart) (Z : Family) (t i x C : PTm n) :=
  let y := pairT i x
  let N := Z.width x*i
  chain (inst2 Z.bases t y) N ⋏ diagonal (form Z.generated.forms t y) N C ⋏
    diagonal (gram (K.partners Z t i x) (inst1 K.rows x*i) N) N C

ipra_subst bounds [subst_width,subst_chain,subst_diagonal,subst_form,subst_gram,subst_partners,subst_inst1]

theorem applied (Z : Family) (t i x : PTm n) :
    let y := pairT i x
    let N := Z.width x*i
    let p := multiplier Z y
    Γ ⊢[PRAAx] scaled (form Z.generated.forms t y)
      (pull (tiles (inst2 Z.reference zero x) (Z.width x) N) (matrix (inst2 Z.bases t y)) N)
      (signed (p*p) zero) N := by
  intro y N p
  have g : Γ ⊢[PRAAx] scaled (form Z.generated.forms t y)
      (inst2 Z.generated.ordinary zero (pairT t y)) (signed (p*p) zero) (inst1 Z.size y) :=
    Z.generated.scaled_at zero t y
  unfold y at g
  ipra_rw [Z.generated_at zero t i x,Z.size_at i x] at g using [subst_scaled,subst_pull]
  exact g

theorem metric_at (K : Chart) (Z : Family) (t i x C : PTm n)
    (h : Γ ⊢[PRAAx] K.root Z x) (d : Γ ⊢[PRAAx] K.bounds Z t i x C) :
    let y := pairT i x
    Γ ⊢[PRAAx] metric (K.frames Z) Z.generated.forms (inst1 K.height y) (inst1 Z.size y) C t y := by
  intro y
  ipra_obtain ⟨hm,f,g⟩ := h
  ipra_obtain ⟨u,a,l⟩ := d
  unfold metric y
  ipra_rw [K.height_at,K.columns_at,K.partners_at,Z.size_at] using [subst_frame,subst_diagonal]
  exact .andI a (transport u (Common.one_le_succ _) (SpreadNeighborRepeatedColumns.primal i hm f)
    (SpreadNeighborRepeatedColumns.dual i hm g) (applied Z t i x) l)

#print axioms metric_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborMetricProgram.Chart
