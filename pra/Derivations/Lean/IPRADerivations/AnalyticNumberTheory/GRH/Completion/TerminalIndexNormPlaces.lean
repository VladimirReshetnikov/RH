import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexNormPrime
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleSigned

/-! # The signed table directly from the field norms

Within the finite range use the Gram comparison and the two norm
valuations. Beyond it the denominator bound suffices. This argument
works for any choice of local basis. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexNorm

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalSupMetric (denominatorOf subst_denominatorOf)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalCorrectedGram (Data)
open TerminalEmbeddingSource (outside)
open TerminalGainPrice (at_shift)
open TerminalIndexEffective (allPrimes)
open TerminalIndexTable (table)
open TerminalLatticeSample (PlaceProof signedTable signedCutoff)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalSourceGain (copiesAt)

variable {Γ : List (Fm PTm 1)} (s : SourceData) (P τ h r : PTm 1) (G V : ZB) (a : Data 1)

def checks (N : PTm 1) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    test s P τ h r G V a (var 0) (var 1))

theorem finite (N C : PTm 1) (hm : Γ ⊢[PRAAx] le one a.degree)
    (hn : Γ ⊢[PRAAx] nonzero (a.q r))
    (cover : Γ ⊢[PRAAx] lt (denominatorOf (a.q r)) N)
    (cap : Γ ⊢[PRAAx] allPrimes s P τ h h)
    (t : Γ ⊢[PRAAx] checks s P τ h r G V a N) :
    Γ ⊢[PRAAx] TerminalCorrectedGain.tests (copiesAt s r) (combined s P τ h r G V a)
      (a.degree*P) (a.q r) (a.degree*P) a.degree N C (var 0) := by
  unfold TerminalCorrectedGain.tests
  ipra_enter [_hi,hp] with [hm,hn,cover] using [subst_denominatorOf,subst_nonzero]
  ipra_split
  · refine .impI ?_
    have f := (t.allOpen.wk.wk.wk.impE Prf.hyp0).impE hp.wk
    have bound := cap.allOpen.wk.wk.impE hp
    have h := at_prime s P τ h r G V a (var 0) (var 1) hp.wk
      (by rw [at_shift]; exact hm.wk) (by rw [at_shift]; exact hn.wk) bound.wk f
    simp only [at_shift,Syn.shift,PTm.subst_mul] at h ⊢
    exact h
  · exact .impI (outside _ _ hp.wk (le_trans cover.wk Prf.hyp0))

def input (B : PTm 2) : TerminalCorrectedProducer.Input :=
  ⟨a,P,B,table s P (τ*h),G,V⟩

theorem places (B : PTm 2) (hm : Γ ⊢[PRAAx] le one a.degree)
    (cap : Γ ⊢[PRAAx] allPrimes s P τ h h) :
    let b := input s P τ h G V a B
    (Γ ⊢[PRAAx] checks s P τ h r G V a ((b.chart r).extent s)) → PlaceProof Γ s b r := by
  intro b t full
  have hn := TerminalSignedCeiling.nonzero_of_rank a.F (a.H r) a.degree
    (TerminalLatticeSample.scalar_rank a r full)
  let z := b.chart r
  have bounds := finite s P τ h r G V a (z.extent s) (signedCutoff z s)
    hm hn (TerminalNewtonSource.cover _ _) cap t
  exact TerminalCorrectedGain.signed (copiesAt s r) z.combined z.clearing z.q z.clearing
    z.degree (z.extent s) (signedCutoff z s) (var 0) (le_add_left _ _) bounds

#print axioms finite
#print axioms places

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexNorm
