import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexNormTwist

/-! # Signed place bounds with a separate twist at each prime

All denominator and rank tests concern the one global determinant.
A local comparison is needed only inside its scheduled prime range. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexNorm

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalSupMetric (denominatorOf subst_denominatorOf)
open RationalValuationColumn (chargesAt)
open TerminalCorrectedGram (Data)
open TerminalEmbeddingSource (outside)
open TerminalGainPrice (at_shift)
open TerminalIndexEffective (allPrimes)
open TerminalLatticeSample (PlaceProof signedCutoff)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalSourceGain (copiesAt)

variable {Γ : List (Fm PTm 1)} (s : SourceData) (P τ h r : PTm 1)
  (a : Data 1) (g v : PTm 2)

def twistChecks (N : PTm 1) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶ twistTest s τ h r a g v)

theorem twist_finite (N C : PTm 1) (hm : Γ ⊢[PRAAx] le one a.degree)
    (hn : Γ ⊢[PRAAx] nonzero (a.q r))
    (cover : Γ ⊢[PRAAx] lt (denominatorOf (a.q r)) N)
    (cap : Γ ⊢[PRAAx] allPrimes s P τ h h)
    (t : Γ ⊢[PRAAx] twistChecks s τ h r a g v N) :
    let E := combined s P τ h r (chargesAt (gammaRatio a g) P) (chargesAt (volumeRatio a v) P) a
    Γ ⊢[PRAAx] TerminalCorrectedGain.tests (copiesAt s r) E
      (a.degree*P) (a.q r) (a.degree*P) a.degree N C (var 0) := by
  intro E
  unfold TerminalCorrectedGain.tests
  ipra_enter [_hi,hp] with [hm,hn,cover] using [subst_denominatorOf,subst_nonzero]
  ipra_split
  · refine .impI ?_
    have f := (t.allOpen.wk.wk.wk.impE Prf.hyp0).impE hp.wk
    have bound := cap.allOpen.wk.wk.impE hp
    have h := twist_at_prime s P τ h r a g v hp.wk hm.wk hn.wk bound.wk f
    simp only [at_shift,Syn.shift,PTm.subst_mul] at h ⊢
    exact h
  · exact .impI (outside _ _ hp.wk (le_trans cover.wk Prf.hyp0))

def twistInput (B : PTm 2) :=
  input s P τ h (chargesAt (gammaRatio a g) P) (chargesAt (volumeRatio a v) P) a B

theorem places_of_twists (B : PTm 2) (hm : Γ ⊢[PRAAx] le one a.degree)
    (cap : Γ ⊢[PRAAx] allPrimes s P τ h h) :
    let b := twistInput s P τ h a g v B
    (Γ ⊢[PRAAx] twistChecks s τ h r a g v ((b.chart r).extent s)) → PlaceProof Γ s b r := by
  intro b t full
  have hn := TerminalSignedCeiling.nonzero_of_rank a.F (a.H r) a.degree
    (TerminalLatticeSample.scalar_rank a r full)
  let z := b.chart r
  have bounds := twist_finite s P τ h r a g v (z.extent s) (signedCutoff z s)
    hm hn (TerminalNewtonSource.cover _ _) cap t
  exact TerminalCorrectedGain.signed (copiesAt s r) z.combined z.clearing z.q z.clearing
    z.degree (z.extent s) (signedCutoff z s) (var 0) (le_add_left _ _) bounds

#print axioms twist_finite
#print axioms places_of_twists

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexNorm
