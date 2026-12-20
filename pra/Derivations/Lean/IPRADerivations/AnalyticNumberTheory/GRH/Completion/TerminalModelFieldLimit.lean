import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelFieldWitness

/-! Combine finitely many demands on one index. Indices range over all term values, so a denominator in the model can exceed every standard numeral. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelInstances.Field

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open GaussianRationalHorner (evaluate)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded)
open TerminalEulerQuotient (original)
open RationalMonicSplitProduct (productRemainder)
open TerminalCrossScalar (rows)
open TerminalLatticeCyclic (normalized)
open TerminalLatticeSample.Pairing (strip)

variable {M : PRAModel} {x : M.V}

export LeanProofs.IPRA.Foundations.GeneratedModels (Eventually)

namespace Eventually
export LeanProofs.IPRA.Foundations.GeneratedModels.Eventually (and realize)
end Eventually

def Root (Ω : Set (Fm PTm 1)) (P m R : PTm 1) (z : PTm 1 → PTm 1) :=
  ∀ D : PTm 1, le one D ∈ Ω → Eventually Ω (fun v =>
    bounded (z v) R one ∈ Ω ∧ bounded (evaluate (original P m) (z v)) one D ∈ Ω)

def Separated (Ω : Set (Fm PTm 1)) (m : PTm 1) (z : PTm 1 → PTm 1) :=
  ∀ A : PTm 1, nontrivial A m Ω → ∃ S : PTm 1, le one S ∈ Ω ∧
    Eventually Ω (fun v => lower (atPoint A m (z v)) one S ∈ Ω)

theorem products {P m R : PTm 1} {z : PTm 1 → PTm 1}
    (hm : le one m ∈ theory M x) (root : Root (theory M x) P m R z)
    (sep : Separated (theory M x) m z)
    {G H : PTm 1} (hg : occurs G m (theory M x)) (hh : occurs H m (theory M x)) :
    occurs (productRemainder (rows (normalized P m) m) G H m) m (theory M x) := by
  obtain ⟨S,hs,a⟩ := sep (strip G m) (strip_nontrivial hg)
  obtain ⟨T,ht,b⟩ := sep (strip H m) (strip_nontrivial hh)
  let B := cost (normalized P m) G H m R * (S*T)
  have h : le one (succ B) ∈ theory M x := of_derivation .nil (Common.one_le_succ B)
  obtain ⟨u,⟨hz,hf⟩,ha,hb⟩ := ((root _ h).and (a.and b)).realize
  exact witness P G H m R (z u) S T (succ B) hm hs ht
    (of_derivation .nil (le_refl (succ B))) hz hf ha hb

#print axioms Eventually.and
#print axioms Eventually.realize
#print axioms products

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelInstances.Field
