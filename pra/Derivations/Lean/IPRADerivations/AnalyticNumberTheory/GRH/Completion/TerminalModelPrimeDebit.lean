import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeValuationOrder
import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelPrimeThreshold
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelPrimeVectors
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountCorrections

/-! For the two fixed scalar allowances the required valuation is independent of the embedding. One signed comparison at a prime suffices. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelPrimes

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalIndexTable (table)
open TerminalEffectivePrice (due)
open TerminalGainPrice (at_variable)

variable {Γ : List (Fm PTm 1)}

variable (s : SourceData) (P τ h r u v : PTm 1)

theorem debit (i p : PTm 1) :
    Γ ⊢[PRAAx] ZT.eq
      (due s P τ h r u (table s P one) (table s P v) i p (var 0))
      (charge s P τ h r u v p) := by
  have first := TerminalIndexTable.at_prime (Γ := Γ) s P one i p (var 0)
  have second := TerminalIndexTable.at_prime (Γ := Γ) s P v i p (var 0)
  have z (t : PTm 1) : inst2 (table s P t).neg i (pairT p (var 0)) = zero := by
    simp only [table,ZB.ofNat,inst2,ConciseIPRA.PTm.subst_zero]
  unfold due charge
  apply ZT.derive
  simp only [at_variable,ZT.toZ_add,ZT.toZ_sub,ZT.toZ_mul,ZT.toZ_ofNat,ZB.toZ_val,
    z,natEq first,natEq second,Q.mk_zero,Q.mk_mul,Q.mk_add,map_zero,map_add,map_mul,sub_zero]

variable {M : PRAModel} {x : M.V}

theorem debit_iff (i p : PTm 1) :
    zle (due s P τ h r u (table s P one) (table s P v) i p (var 0)) (ZT.ofNat zero) ∈ theory M x ↔
    zle (charge s P τ h r u v p) (ZT.ofNat zero) ∈ theory M x := by
  have eq := debit (Γ := []) s P τ h r u v i p
  exact ⟨fun hd => of_derivation (ipra_uses [hd])
    (RationalPrimeValuationOrder.zle_congr eq.wk (ZT.eq_refl _) Prf.hyp0),
    fun hd => of_derivation (ipra_uses [hd])
      (RationalPrimeValuationOrder.zle_congr (ZT.eq_symm eq).wk (ZT.eq_refl _) Prf.hyp0)⟩

#print axioms debit
#print axioms debit_iff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelPrimes
