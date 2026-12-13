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
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalModelInstances (ex_iff all_iff)
open TerminalContext (close Uses)
open TerminalRateAccount (prepend item row)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalCorrectedGram (Data)
open TerminalGainPrice (at_variable)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalIndexSplit (chargedAction subst_chargedAction vectorWitness)
open TerminalStandardBasis (simple subst_simple)
open TerminalStandardTail (valid)
open TerminalModelPrimes (charge regularAt regular_iff positive_iff integral_iff pole contributes support relation_iff)
open TerminalPrimeRecurrence (required residual choices check of_check inactive shallow bonus deep)
open TerminalLatticeSample (fixed cutoff)
open Primes (prime)

variable {Γ : List (Fm PTm 1)}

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
    have clean := (integral_iff gen _ _ _).mpr bad
    have use := prepend clean (prepend hp (by simp [Uses] : Uses (theory M x) []))
    exact (lattice_iff gen _ _ _).mp (close (maximal M x) use
      (of_integral _ _ _ (item use 1) (item use 0)))
  by_cases paid : check s τ h r a p ∈ theory M x
  · have use := prepend paid (prepend hm (prepend hp (by simp [Uses] : Uses (theory M x) [])))
    exact of_relation s τ h r d L gen hm p hp (close (maximal M x) use
      (of_check s τ h r a p (item use 2) (item use 1) (item use 0)))
  refine hs p ⟨⟨hi,hp,?_⟩,?_⟩ paid bad
  · rcases exceptional with e | b
    · exact Or.inl ⟨e,support s gen ok P τ h r (a.auxiliary r) d.columns p hp e⟩
    · exact Or.inr b
  by_cases src : contributes s (theory M x) p
  · exact Or.inl src
  right
  by_contra no
  have clean : neg (deep s τ h r a p (bonus s p)) ∈ theory M x := no
  have free := inactive s p gen ok hp src
  have use := prepend clean <| prepend free <| prepend level <| prepend ok <|
    prepend hp (by simp [Uses] : Uses (theory M x) [])
  exact paid (close (maximal M x) use (shallow s p τ h r a
    (item use 4) (item use 3) (item use 2) (item use 1) (item use 0)))

#print axioms lattices_of_demands

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStable
