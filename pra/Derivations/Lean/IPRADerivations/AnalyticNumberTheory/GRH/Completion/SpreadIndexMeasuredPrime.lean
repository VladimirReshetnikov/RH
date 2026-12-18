import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdentityReadout
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProductCode
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexUniformPrime

/-! # The measured columns as their own supports

Install W = R B directly in both packets. Its graph uses the same code
as the support calculation because multiplication by the identity fixes
a canonical matrix product. The local frame on these coordinates has
no positive cost. -/

set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalGraphColumns (subst_S subst_changeTable)
open RationalIntegralColumns (subst_weightedTail)
open RationalLocalClearing.Readout (direct direct_checks direct_price)
open RationalMatrixAlgebra (matMul subst_matMul identityMat subst_identityMat product_code matMul_id_left)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalIndexSplit (scalar)
open TerminalLatticeCyclic (normalized)
open TerminalTraceGram (Data)
open TerminalWeightedPair (atInput)

theorem MixedData.clears_congr {n : ℕ} {Γ : List (Fm PTm n)} {c : MixedData n}
    {a : TerminalCorrectedGram.Data n} {p q W W' L k : PTm n}
    (e : Γ ⊢[PRAAx] W ≐ W') (h : Γ ⊢[PRAAx] c.clears a p q W L k) :
    Γ ⊢[PRAAx] c.clears a p q W' L k := by
  refine .andI h.andE₁ (.andI h.andE₂.andE₁ ?_)
  simp only [graphTests]
  ipra_rw [← e] using [subst_weightedTail,subst_changeTable,subst_S]
  exact h.andE₂.andE₂

namespace BasisExponents

variable {Γ : List (Fm PTm 2)} (a : Data 1) (L r R B m : PTm 1) (z : ZT 2) (N : PTm 1)

theorem measured_prime (hp : Γ ⊢[PRAAx] prime (var 0))
    (hm : Γ ⊢[PRAAx] le one (Syn.shift a.degree))
    (hf : Γ ⊢[PRAAx] RationalIntegralBuffers.coefficients (var 0)
      (scalarAt (normalized a.generator a.degree) (var 1)) (scalarAt a.degree (var 1)))
    (hh : Γ ⊢[PRAAx] le one (Syn.shift a.rows))
    (hs : Γ ⊢[PRAAx] le one (Syn.shift a.support))
    (hk : Γ ⊢[PRAAx] le one (Syn.shift r))
    (hr : Γ ⊢[PRAAx] le (Syn.shift r) (Syn.shift a.columns))
    (hg : Γ ⊢[PRAAx] (gammaRange a L r).shift) (ranges : Γ ⊢[PRAAx] (primaryRanges a L).shift)
    (out : Γ ⊢[PRAAx] le (Syn.shift N) (var 0) ⟶
      primaryTests a L r (var 0) (var 1) z (ZT.ofNat zero) zero) :
    let W := matMul R B a.support m r
    let D := atInput (corrected a L r W z (ZT.ofNat zero) N) (var 1)
    Γ ⊢[PRAAx] (correction a L r W z (ZT.ofNat zero) N).clears D (var 0) (scalar (var 0) z)
      (Syn.shift W) (Syn.shift a.support) (scalarAt r (var 1)) := by
  intro W D
  have act := direct_checks (Syn.shift a.support) one hp
  have price : Γ ⊢[PRAAx] zle (RationalPrimeValuation.value (var 0)
      (inverse a (direct (Syn.shift a.support)) (var 0) (var 1))) (ZT.ofNat zero) := by
    unfold inverse
    rw [show scalarAt a.support (var 1 : PTm 2) = Syn.shift a.support from
      TerminalWeightedWitness.read _]
    exact direct_price hp hs
  have same : Γ ⊢[PRAAx] Syn.shift (matMul (identityMat a.support) W a.support a.support r) ≐
      Syn.shift W := by
    simp only [W,Syn.shift,subst_matMul,subst_identityMat]
    exact product_code (matMul_id_left _ _ _)
  have e : Syn.shift (identityMat a.support) = identityMat (Syn.shift a.support) := subst_identityMat _ _
  exact MixedData.clears_congr same (uniform_prime a L r W z (ZT.ofNat zero) N
    (identityMat a.support) a.support (t := direct (Syn.shift a.support))
    (U := RationalLocalClearing.Readout.identityAction) (m := one) (y := Syn.shift a.support)
    hp hm hf hh hk hr (by rw [e]; exact act) hg ranges price out)

#print axioms measured_prime

end BasisExponents
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack
