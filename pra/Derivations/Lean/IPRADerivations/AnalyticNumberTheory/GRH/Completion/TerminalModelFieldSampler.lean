import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelFieldGenerator
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceRoots

/-! Produce the root estimates without a rank assumption. The label can change with the requested precision, and no coherence between the lists is used for these estimates. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelInstances.Field

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open GaussianRationalHorner (evaluate qzero)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded)
open RationalGaussianEmbedding (embed)
open TerminalEulerQuotient (original)
open TerminalTraceGram (Data)
open TerminalLatticeSample (fieldInput)
open RationalSupMetric (denominatorOf)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open RationalMonicEmbeddingUniformResidual (root_row_at)
open TerminalLatticeSource (points radius at_scale)

variable {M : PRAModel} {x : M.V}

def point (P m u i : PTm 1) :=
  entry (points P m (succ (TerminalLatticeSource.cost P m * u))) i

def sample (P m : PTm 1) (i : PTm 1 → PTm 1) := fun u => point P m u (i u)

theorem root_at (P m u i D : PTm 1) (hi : lt i m ∈ theory M x)
    (hd : le one D ∈ theory M x) (hu : le D u ∈ theory M x) :
    bounded (point P m u i) (radius P m) one ∈ theory M x ∧
    bounded (evaluate (original P m) (point P m u i)) one D ∈ theory M x := by
  let Δ := [lt i m, le one D, le D u]
  have use : Uses (theory M x) Δ := by simp [Uses,Δ,hi,hd,hu]
  have get (k : Fin Δ.length) : Δ ⊢[PRAAx] Δ.get k := .hyp (List.get_mem _ _)
  let B := TerminalLatticeSource.cost P m
  have pos := Common.one_le_succ (Γ := Δ) (B*u)
  have hm := le_trans (Common.one_le_succ i) (get 0)
  have h := root_row_at _ _ _ _ _ _ _ (at_scale P m _ hm pos) (get 0)
  have fee := le_trans (mul_le_mul_left B (get 2)) (le_succ_self _)
  exact ⟨close (maximal M x) use h.andE₁,close (maximal M x) use
    (bounded_radius_mono _ _ _ _ _ pos (get 1) (le_congr (.eqRefl _) (one_mul _).eqSymm fee) h.andE₂)⟩

theorem sampled_root (P m : PTm 1) (i : PTm 1 → PTm 1)
    (h : ∀ u, lt (i u) m ∈ theory M x) :
    Root (theory M x) P m (radius P m) (sample P m i) :=
  fun D hd => ⟨D,fun u hu => root_at P m u _ D (h u) hd hu⟩

theorem first_root (P m : PTm 1) (h : le one m ∈ theory M x) :
    Root (theory M x) P m (radius P m) (sample P m (fun _ => zero)) :=
  sampled_root P m _ fun _ => h

theorem field_of_samples (g : Generated M x) (a : Data 1) (L r : PTm 1)
    (hm : le one a.degree ∈ theory M x)
    (integral : ∀ i : PTm 1, lt i a.degree ∈ theory M x →
      (denominatorOf (entry a.generator i) ≐ one) ∈ theory M x)
    (constant : (embed (entry a.generator (pred a.degree)) ≐ qzero) ∉ theory M x)
    (i : PTm 1 → PTm 1) (hi : ∀ u, lt (i u) a.degree ∈ theory M x)
    (c : Cauchy (theory M x) (sample a.generator a.degree i))
    (h : Minimal (theory M x) a.degree (sample a.generator a.degree i)) :
    fieldInput a L r ∈ theory M x :=
  field_of_minimal g a L r hm integral constant (sampled_root _ _ i hi) c h

#print axioms root_at
#print axioms sampled_root
#print axioms first_root
#print axioms field_of_samples

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelInstances.Field
