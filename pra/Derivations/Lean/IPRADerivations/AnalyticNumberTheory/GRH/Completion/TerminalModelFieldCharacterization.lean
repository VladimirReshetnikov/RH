import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelFieldConverse

/-! Characterize the quotient domain by one bounded root family. For a Cauchy family it suffices to exclude each lower-degree relation in the limit. Separation of the first computed sample family needs no Cauchy hypothesis. -/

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
open GaussianRationalLowerOrder (lower_upper_order)
open TerminalCrossScalar (rows)
open TerminalLatticeCyclic (normalized)
open TerminalQuotientDomain (domain)

variable {M : PRAModel} {x : M.V}

theorem incompatible {q S D : PTm 1} (hs : le one S ∈ theory M x)
    (h : lt S D ∈ theory M x) (a : lower q one S ∈ theory M x) :
    bounded q one D ∉ theory M x := by
  intro b
  let Δ := [le one S, lt S D, lower q one S, bounded q one D]
  have use : Uses (theory M x) Δ := by simp [Uses,Δ,hs,h,a,b]
  have get (k : Fin Δ.length) : Δ ⊢[PRAAx] Δ.get k := .hyp (List.get_mem _ _)
  have e := lower_upper_order q one S one D (get 0)
    (le_trans (Common.one_le_succ _) (get 1)) (get 2) (get 3)
  have bad : le D S ∈ theory M x := close (maximal M x) use (le_congr (one_mul _) (one_mul _) e)
  exact close (maximal M x) (Γ := [le D S,lt S D]) (by simp [Uses,bad,h])
    (le_lt_absurd Fm.bot Prf.hyp0 Prf.hyp1)

theorem minimal_of_separated {m : PTm 1} {z : PTm 1 → PTm 1}
    (h : Separated (theory M x) m z) : Minimal (theory M x) m z := by
  intro A ha e
  obtain ⟨S,hs,b⟩ := h A ha
  have pos : le one (succ S) ∈ theory M x :=
    close (maximal M x) (Γ := []) (by simp [Uses]) (Common.one_le_succ S)
  have ltS : lt S (succ S) ∈ theory M x :=
    close (maximal M x) (Γ := []) (by simp [Uses]) (le_refl (succ S))
  obtain ⟨_,u,v⟩ := (b.and (e _ pos)).realize
  exact incompatible hs ltS u v

theorem domain_iff_separated (g : Generated M x) {P m R : PTm 1} {z : PTm 1 → PTm 1}
    (hm : le one m ∈ theory M x) (root : Root (theory M x) P m R z) :
    domain (rows (normalized P m) m) m ∈ theory M x ↔ Separated (theory M x) m z :=
  ⟨fun h => separated_of_coprime root ((domain_iff_coprime g P m hm).mp h),
    fun h => domain_of_coefficients g _ _ fun _ _ _ _ => products g hm root h⟩

theorem domain_iff_minimal (g : Generated M x) {P m R : PTm 1} {z : PTm 1 → PTm 1}
    (hm : le one m ∈ theory M x) (root : Root (theory M x) P m R z)
    (c : Cauchy (theory M x) z) :
    domain (rows (normalized P m) m) m ∈ theory M x ↔ Minimal (theory M x) m z :=
  (domain_iff_separated g hm root).trans ⟨minimal_of_separated,separated_of_minimal root c⟩

theorem domain_iff_first (g : Generated M x) (P m : PTm 1) (hm : le one m ∈ theory M x) :
    domain (rows (normalized P m) m) m ∈ theory M x ↔
      Separated (theory M x) m (sample P m (fun _ => zero)) :=
  domain_iff_separated g hm (first_root P m hm)

#print axioms incompatible
#print axioms minimal_of_separated
#print axioms domain_iff_separated
#print axioms domain_iff_minimal
#print axioms domain_iff_first

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelInstances.Field
