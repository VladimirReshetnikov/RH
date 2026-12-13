import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRowEstimate

/-! Reduce an internally finite sum at a single precision. The number of terms can be nonstandard in a generated model. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open HeckeColengthResidueSums (weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open HeckeColengthPackedMinor (width)
open Primes (prime)
open Valuation (val)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open TerminalJetExponential (scales)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalPrimeValuation (nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem sum_reduced_zero (f : PTm 2) (q N y : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hz : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      rem (inst2 f (var 0) (Syn.shift y)) (Syn.shift q) ≐ zero)) :
    Γ ⊢[PRAAx] rem (ap2 (sumF f) N y) q ≐ zero := by
  have triv : Γ ⊢[PRAAx] ap2 (sumF zero) N zero ≐ zero := by
    apply sum_zero_of_bounded
    ipra_enter [_hi]
    rw [SumTactics.inst2_zero]
    exact .eqRefl zero
  refine .eqTrans ?_ ((congrAp2 remF triv (.eqRefl q)).eqTrans (rem_zero _))
  apply rem_sum_congr f zero _ _ _ (Common.pos_of_one_le hq)
  ipra_enter [hi]
  rw [SumTactics.inst2_zero]
  exact (hz.allOpen.wk.impE hi).eqTrans (rem_zero _).eqSymm

variable {M : PRAModel} {x : M.V}

theorem sum_vanishes (g : Generated M x) (f : PTm 2) (q N y : PTm 1)
    (hq : le one q ∈ theory M x)
    (hz : ∀ i : PTm 1, lt i N ∈ theory M x → (rem (inst2 f i y) q ≐ zero) ∈ theory M x) :
    (rem (ap2 (sumF f) N y) q ≐ zero) ∈ theory M x := by
  have allZero : Fm.all (lt (var 0) (Syn.shift N) ⟶
      rem (inst2 f (var 0) (Syn.shift y)) (Syn.shift q) ≐ zero) ∈ theory M x := by
    rw [all_iff g]
    simp only [Fm.subst_imp,Fm.subst_eq,subst_lt,rem,subst_ap2,subst_inst2,PTm.subst_zero,
      Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
    exact hz
  have use := prepend hq (prepend allZero (by simp [Uses] : Uses (theory M x) []))
  exact close (maximal M x) use (sum_reduced_zero f q N y (item use 0) (item use 1))

#print axioms sum_reduced_zero
#print axioms sum_vanishes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
