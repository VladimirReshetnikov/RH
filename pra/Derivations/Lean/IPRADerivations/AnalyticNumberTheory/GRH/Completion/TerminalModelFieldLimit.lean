import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelFieldWitness

/-! Combine finitely many demands on one index. Indices range over all term values, so a denominator in the model can exceed every standard numeral. -/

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
open RationalMonicSplitProduct (productRemainder)
open TerminalCrossScalar (rows)
open TerminalLatticeCyclic (normalized)
open TerminalLatticeSample.Pairing (strip)

variable {M : PRAModel} {x : M.V}

def Eventually (Ω : Set (Fm PTm 1)) (p : PTm 1 → Prop) :=
  ∃ u : PTm 1, ∀ v : PTm 1, le u v ∈ Ω → p v

theorem Eventually.and {p q : PTm 1 → Prop}
    (a : Eventually (theory M x) p) (b : Eventually (theory M x) q) :
    Eventually (theory M x) (fun v => p v ∧ q v) := by
  obtain ⟨u,hu⟩ := a
  obtain ⟨v,hv⟩ := b
  refine ⟨u+v,fun w h => ⟨hu w ?_,hv w ?_⟩⟩
  · exact close (maximal M x) (Γ := [le (u+v) w]) (by simp [Uses,h])
      (le_trans (le_add_right _ _) Prf.hyp0)
  · exact close (maximal M x) (Γ := [le (u+v) w]) (by simp [Uses,h])
      (le_trans (le_add_left _ _) Prf.hyp0)

theorem Eventually.realize {p : PTm 1 → Prop} (a : Eventually (theory M x) p) :
    ∃ v, p v := by
  obtain ⟨v,h⟩ := a
  exact ⟨v,h v (close (maximal M x) (Γ := []) (by simp [Uses]) (le_refl _))⟩

def Root (Ω : Set (Fm PTm 1)) (P m R : PTm 1) (z : PTm 1 → PTm 1) :=
  ∀ D : PTm 1, le one D ∈ Ω → Eventually Ω (fun v =>
    bounded (z v) R one ∈ Ω ∧ bounded (evaluate (original P m) (z v)) one D ∈ Ω)

def Separated (Ω : Set (Fm PTm 1)) (m : PTm 1) (z : PTm 1 → PTm 1) :=
  ∀ A : PTm 1, nontrivial A m Ω → ∃ S : PTm 1, le one S ∈ Ω ∧
    Eventually Ω (fun v => lower (atPoint A m (z v)) one S ∈ Ω)

theorem products (g : Generated M x) {P m R : PTm 1} {z : PTm 1 → PTm 1}
    (hm : le one m ∈ theory M x) (root : Root (theory M x) P m R z)
    (sep : Separated (theory M x) m z)
    {G H : PTm 1} (hg : occurs G m (theory M x)) (hh : occurs H m (theory M x)) :
    occurs (productRemainder (rows (normalized P m) m) G H m) m (theory M x) := by
  obtain ⟨S,hs,a⟩ := sep (strip G m) (strip_nontrivial hg)
  obtain ⟨T,ht,b⟩ := sep (strip H m) (strip_nontrivial hh)
  let B := cost (normalized P m) G H m R * (S*T)
  have h : le one (succ B) ∈ theory M x :=
    close (maximal M x) (Γ := []) (by simp [Uses]) (Common.one_le_succ B)
  obtain ⟨u,⟨hz,hf⟩,ha,hb⟩ := ((root _ h).and (a.and b)).realize
  exact witness g P G H m R (z u) S T (succ B) hm hs ht
    (close (maximal M x) (Γ := []) (by simp [Uses]) (le_refl (succ B))) hz hf ha hb

#print axioms Eventually.and
#print axioms Eventually.realize
#print axioms products

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelInstances.Field
