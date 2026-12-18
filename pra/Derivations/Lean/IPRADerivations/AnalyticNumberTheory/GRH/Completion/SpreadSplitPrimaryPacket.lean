import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitGreenOrder
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrimaryTuple

/-! # The primary packet meets the marked one-place rank budget

Use the exact primitive census and the group order formula to
identify the mass. The indexing of primary components and their
Frobenius multiplicities are the remaining inputs to the packet. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
  (labels tuplePacket tupleData tuple_budget)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open LeanProofs.IPRA.Analysis.RationalTranslatedRank (budget subst_budget)
open SpreadDualVolume (dimension)
open SpreadSingular (field)
open Labels.Primitive (census_at)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D W : PTm 2} {p N z r k M : PTm n}

theorem primary_budget (hp : Γ ⊢[PRAAx] Primes.prime p) (hn : Γ ⊢[PRAAx] le one N)
    (h : Γ ⊢[PRAAx] labels D W p N z) :
    Γ ⊢[PRAAx] budget (tuplePacket D W) (Tuple.total p N one) (tupleData p N z)
      (ModularArithmetic.ColumnFrames.PrimaryFamily.mass p N (quo (phi (WordField.size p N)) N)) := by
  have hf : Γ ⊢[PRAAx] field p N := .andI hp.andE₁ (.andI hn hp)
  have a := census_at hp hn
  exact tuple_budget hf h (a.andE₁.eqTrans (congrMul (.eqRefl _) a.andE₂))

theorem Bessel.marked_primary_budget (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hd : Γ ⊢[PRAAx] le two (dimension r k)) (hm : Γ ⊢[PRAAx] le one M)
    (h : Γ ⊢[PRAAx] labels D W p (dimension r k) z) :
    let N := dimension r k
    Γ ⊢[PRAAx] budget (tuplePacket D W) (Tuple.total p N one) (tupleData p N z) (goodMass p r k one M) := by
  ipra_rw [marked_mass_exact hp hd hm] using [subst_budget]
  exact primary_budget hp (le_trans Common.one_le_two hd) h

#print axioms Bessel.marked_primary_budget

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
