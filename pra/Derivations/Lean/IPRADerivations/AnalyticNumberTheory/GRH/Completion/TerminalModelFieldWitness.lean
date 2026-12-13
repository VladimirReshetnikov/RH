import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelFieldCoefficients

/-! Transfer the one-point test to a generated model. Nonzero entries and lower bounds refer only to rational coefficient lists and Gaussian samples. -/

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
open RationalGaussianEmbedding (embed_congr)
open RationalMonicSplitProduct (productRemainder)
open TerminalCrossScalar (rows)
open TerminalLatticeCyclic (normalized)
open TerminalLatticeSample.Pairing (strip strip_at)

variable {M : PRAModel} {x : M.V}

def nontrivial (P m : PTm 1) (Ω : Set (Fm PTm 1)) :=
  ∃ i : PTm 1, lt i m ∈ Ω ∧ (embed (entry P i) ≐ qzero) ∉ Ω

def atPoint (P m z : PTm 1) := TerminalGeneratorReadback.value P m z

theorem strip_nontrivial {G m : PTm 1} (h : occurs G m (theory M x)) :
    nontrivial (strip G m) m (theory M x) := by
  obtain ⟨i,hi,ne⟩ := h
  refine ⟨i,hi,?_⟩
  intro e
  apply ne
  exact close (maximal M x) (Γ := [lt i m, embed (entry (strip G m) i) ≐ qzero])
    (by simp [Uses,hi,e]) ((embed_congr (strip_at G m i Prf.hyp0)).eqSymm.eqTrans Prf.hyp1)

theorem witness (g : Generated M x) (P G H m R z S T D : PTm 1)
    (hm : le one m ∈ theory M x) (hs : le one S ∈ theory M x) (ht : le one T ∈ theory M x)
    (hd : lt (cost (normalized P m) G H m R * (S*T)) D ∈ theory M x)
    (hz : bounded z R one ∈ theory M x)
    (hf : bounded (evaluate (original P m) z) one D ∈ theory M x)
    (hg : lower (atPoint (strip G m) m z) one S ∈ theory M x)
    (hh : lower (atPoint (strip H m) m z) one T ∈ theory M x) :
    occurs (productRemainder (rows (normalized P m) m) G H m) m (theory M x) := by
  let Δ := [le one m, le one S, le one T, lt (cost (normalized P m) G H m R * (S*T)) D,
    bounded z R one, bounded (evaluate (original P m) z) one D,
    lower (atPoint (strip G m) m z) one S, lower (atPoint (strip H m) m z) one T]
  have use : Uses (theory M x) Δ := by simp [Uses,Δ,hm,hs,ht,hd,hz,hf,hg,hh]
  have get (k : Fin Δ.length) : Δ ⊢[PRAAx] Δ.get k := .hyp (List.get_mem _ _)
  exact (occurs_iff g _ _).mpr (close (maximal M x) use (detect_original P G H m R z S T D
    (get 0) (get 1) (get 2) (get 3) (get 4) (get 5) (get 6) (get 7)))

#print axioms strip_nontrivial
#print axioms witness

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelInstances.Field
