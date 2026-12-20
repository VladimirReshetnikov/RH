import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalStableResidual

/-! Complete every local basis obligation in a generated model from the residual ones. -/

set_option autoImplicit false
set_option maxHeartbeats 1480000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStable

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open TerminalModelNumerals (Generated)
open TerminalRateAccount (row)
open LeanProofs.IPRA.Foundations.MaximalContexts (item)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalIndexSplit (chargedAction)
open TerminalStandardTail (valid)
open TerminalModelPrimes (integral_iff pole contributes support)
open TerminalPrimeRecurrence (check of_check inactive shallow bonus deep)
open TerminalLatticeSample (fixed)

variable {M : PRAModel} {x : M.V}
variable (s : SourceData) (P τ h k r : PTm 1) (d : TerminalTraceGram.Data 1) (L : PTm 1)

theorem lattices_of_demands (gen : Generated M x)
    (ok : valid s (var 0) ∈ theory M x) (level : le s.far s.exceptionPrime ∈ theory M x)
    (hm : le one d.degree ∈ theory M x) (hs : demands s P τ h k r d L (theory M x)) :
    lattices s P τ h r (row s P one) (row s P d.columns) d L k ∈ theory M x := by
  apply (needed_iff s P τ h r (fixed d L r) d.columns gen hm _).mpr
  intro p hi hp z exceptional
  let a := fixed d L r
  let Y := chargedAction s τ h r a p (var 0)
  by_cases bad : pole (theory M x) p Y d.degree
  case neg =>
    have clean := (integral_iff _ _ _).mpr bad
    exact (lattice_iff gen _ _ _).mp (of_derivation (ipra_uses [hp, clean])
      (of_integral _ _ _ Prf.hyp0 Prf.hyp1))
  by_cases paid : check s τ h r a p ∈ theory M x
  · exact of_relation s τ h r d L gen hm p hp (of_derivation (ipra_uses [hp, hm, paid])
      (of_check s τ h r a p Prf.hyp0 Prf.hyp1 Prf.hyp2))
  refine hs p ⟨⟨hi,hp,?_⟩,?_⟩ paid bad
  · rcases exceptional with e | b
    · exact Or.inl ⟨e,support s ok P τ h r (a.auxiliary r) d.columns p hp e⟩
    · exact Or.inr b
  by_cases src : contributes s (theory M x) p
  · exact Or.inl src
  right
  by_contra no
  have clean : neg (deep s τ h r a p (bonus s p)) ∈ theory M x := no
  have free := inactive s p ok hp src
  have use := ipra_uses [hp, ok, level, free, clean]
  exact paid (of_derivation use (shallow s p τ h r a
    (item use 0) (item use 1) (item use 2) (item use 3) (item use 4)))

#print axioms lattices_of_demands

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStable
