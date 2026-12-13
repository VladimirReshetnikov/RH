import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCutoffPartner

/-! Read an ordered list of edges from the network. Each occurrence
uses the corresponding exponent and partner map. Repetition of an
edge does not require a separate copy of its partner table. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Primes (prime)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence sequence_decode)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open TerminalJetExponential (starts subst_starts)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def edgeBody : PTm 2 :=
  entry (fstT (var 1)) (entry (sndT (var 1)) (var 0))

def chosenExponents (E F m : PTm n) := sequence edgeBody m (pairT E F)
ipra_subst chosenExponents

def routedGamma (p N X Q c E A a : PTm n) :=
  gammaTable p (entry E a) N X (routedSeries X Q c (entry A a)) (Q*c)
ipra_subst routedGamma

private def choiceBody : PTm 2 :=
  let data := var 1
  let u := fstT (fstT data)
  let v := sndT (fstT data)
  let w := fstT (sndT data)
  let z := sndT (sndT data)
  routedGamma (fstT u) (sndT u) (fstT v) (sndT v) (fstT w) (sndT w)
    (fstT z) (entry (sndT z) (var 0))

def chosenGamma (p N X Q c E A F m : PTm n) :=
  sequence choiceBody m (pairT (pairT (pairT p N) (pairT X Q)) (pairT (pairT c E) (pairT A F)))
ipra_subst chosenGamma

theorem chosen_exponents_at (E F m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (chosenExponents E F m) i ≐ entry E (entry F i) := by
  refine (sequence_decode edgeBody hi).eqTrans ?_
  ipra_eval [edgeBody,subst_entry]

theorem chosen_gamma_at (p N X Q c E A F m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (chosenGamma p N X Q c E A F m) i ≐ routedGamma p N X Q c E A (entry F i) := by
  refine (sequence_decode choiceBody hi).eqTrans ?_
  ipra_eval [choiceBody,subst_entry,subst_routedGamma]

#print axioms chosen_exponents_at
#print axioms chosen_gamma_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
