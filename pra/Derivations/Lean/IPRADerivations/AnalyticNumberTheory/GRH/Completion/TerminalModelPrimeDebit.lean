import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelPrimeVectors
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountCorrections

/-! For the two fixed scalar allowances the required valuation is independent of the embedding. One signed comparison at a prime suffices. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelPrimes

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory)
open TerminalModelNumerals (Generated)
open TerminalModelInstances (ex_iff all_iff)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalCorrectedGram (Data)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open Primes (prime)
open TerminalIndexSplit (vectorNeeded vectorWitness subst_vectorWitness chargedAction subst_chargedAction)
open TerminalLatticeCyclic (vectorEquation subst_vectorEquation)
open TerminalIndexedMatrix (lift subst_lift)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open TerminalWeightedLocal (coefficients subst_coefficients)
open TerminalStandardBasis (simple subst_simple)
open TerminalIndexTable (table)
open TerminalEffectivePrice (due subst_due)
open RationalDeterminantPrimeIntegral (integralMatrix)
open TerminalNewtonPrefix (subst_zle)
open TerminalIndexEffective (request)
open TerminalRateAccount (row)
open TerminalContext (close Uses)
open TerminalModelGuard (maximal)
open TerminalGainPrice (at_variable)

variable {Γ : List (Fm PTm 1)}

variable (s : SourceData) (P τ h r u v : PTm 1)

def charge (p : PTm 1) :=
  ZT.ofNat (P*two*r)*s.rounded.val p (var 0) -
    ZT.ofNat (two*request s P τ h p (var 0) +
      u*TerminalIndexTable.row s P one p (var 0) + TerminalIndexTable.row s P v p (var 0))

theorem debit (i p : PTm 1) :
    Γ ⊢[PRAAx] ZT.eq
      (due s P τ h r u (table s P one) (table s P v) i p (var 0))
      (charge s P τ h r u v p) := by
  have first := TerminalIndexTable.at_prime (Γ := Γ) s P one i p (var 0)
  have second := TerminalIndexTable.at_prime (Γ := Γ) s P v i p (var 0)
  have z (t : PTm 1) : inst2 (table s P t).neg i (pairT p (var 0)) = zero := by
    simp only [table,ZB.ofNat,inst2,PTm.subst_zero]
  unfold due charge
  apply ZT.derive
  simp only [at_variable,ZT.toZ_add,ZT.toZ_sub,ZT.toZ_mul,ZT.toZ_ofNat,ZB.toZ_val,
    z,natEq first,natEq second,Q.mk_zero,Q.mk_mul,Q.mk_add,map_zero,map_add,map_mul,sub_zero]

variable {M : PRAModel} {x : M.V}

theorem debit_iff (i p : PTm 1) :
    zle (due s P τ h r u (table s P one) (table s P v) i p (var 0)) (ZT.ofNat zero) ∈ theory M x ↔
    zle (charge s P τ h r u v p) (ZT.ofNat zero) ∈ theory M x := by
  constructor
  · intro hd
    have use := TerminalRateAccount.prepend hd (by simp [Uses] : Uses (theory M x) [])
    refine close (maximal M x) use ?_
    have h₀ := TerminalRateAccount.item use 0
    ipra_zle zsl h₀ with ZT.toZ_eq (debit s P τ h r u v i p)
  · intro hd
    have use := TerminalRateAccount.prepend hd (by simp [Uses] : Uses (theory M x) [])
    refine close (maximal M x) use ?_
    have h₀ := TerminalRateAccount.item use 0
    ipra_zle zsl h₀ with -ZT.toZ_eq (debit s P τ h r u v i p)

#print axioms debit
#print axioms debit_iff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelPrimes
