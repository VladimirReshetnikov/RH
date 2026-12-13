import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGaussFamily

/-! Pay for a whole set of residual primes in the pointed model with one scaled integer polynomial. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGauss

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (close Uses)
open TerminalRateAccount (prepend item)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalPrimeRecurrence (choices residual polynomial)
open TerminalModelPrimes (relationAt)
open TerminalIndexSplit (chargedAction)
open TerminalLatticeSample (fixed)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V}
variable (s : SourceData) (P τ h k r : PTm 1) (d : Data 1) (L T S Q N : PTm 1)

theorem choices_of_certificate (ht : le one T ∈ theory M x) (hs : le one S ∈ theory M x)
    (ok : certificate r (fixed d L r) T S Q N ∈ theory M x)
    (rest : ∀ p : PTm 1, residual s P τ h k r d L (theory M x) p →
      room s τ h r p T S ∉ theory M x →
      TerminalPrimeRecurrence.check s τ h r (fixed d L r) p ∈ theory M x ∨
      relationAt (theory M x) p (chargedAction s τ h r (fixed d L r) p (var 0)) d.degree) :
    choices s P τ h k r d L (theory M x) := by
  intro p need
  by_cases fits : room s τ h r p T S ∈ theory M x
  · have use := prepend ok <| prepend fits <| prepend hs <| prepend ht <| prepend need.1.2.1
      (by simp [Uses] : Uses (theory M x) [])
    exact Or.inl (close (maximal M x) use <| check_of_certificate s τ h r (fixed d L r) p T S Q N
      (item use 4) (item use 3) (item use 2) (item use 1) (item use 0))
  · exact rest p need fits

#print axioms choices_of_certificate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGauss
