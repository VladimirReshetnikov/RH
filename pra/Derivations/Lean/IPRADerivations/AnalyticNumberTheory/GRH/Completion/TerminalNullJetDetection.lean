import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.Algebra.FiniteAlgebra.ResidueCoordinateModels
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelInstances
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountTests

/-! A nonzero coefficient yields a named surviving coordinate after multiplication
by the direction determinants, even for nonstandard degree and precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.MaximalContexts (item)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthPackedMinor (width)
open Primes (prime)

variable {M : PRAModel} {x : M.V}

export LeanProofs.IPRA.Algebra.FiniteAlgebra (zero_iff)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (exists_nonzero_coordinate)

theorem surviving_coordinate (p D S H m J U M₀ K A B E N r Q Y i : PTm 1)
    (hp : prime p ∈ theory M x) (hD : le one D ∈ theory M x) (hi : lt i D ∈ theory M x)
    (live : (rem (entry Y i) (pw p (succ H)) ≐ zero) ∉ theory M x) :
    let Z := networkProduct p D S H m J U M₀ K A B E N r Q
    ∃ l : PTm 1, lt l (width (liftPacket p D S H)) ∈ theory M x ∧
      (entry (liftMul p D S H Z Y) l ≐ zero) ∉ theory M x := by
  intro Z
  refine exists_nonzero_coordinate (X := liftMul p D S H Z Y) ?_
  intro zeroes
  have use := ipra_uses [hp, hD, zeroes, hi]
  apply live
  apply of_derivation use
  have h := cancel_network p D S H m J U M₀ K A B E N r Q (item use 0) (item use 1) Y (item use 2)
  ipra_elim h at i with [Prf.hyp3] using [multiple,subst_entry]

#print axioms surviving_coordinate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
