import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorProjection

/-! # Rational constants as mixed trace inputs

Store the decoded positive denominator and repeat the signed integer
numerator at every embedding. Reading the packet recovers the same
Gaussian rational even for an unnormalized input code. -/

set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorProjection

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianScaledProximity (factor subst_factor divide)
open RationalArgmin (denominator_positive)
open RationalGaussianEmbedding (embed subst_embed embed_recode)
open RationalIntegerNormalization (normalize subst_normalize)
open RationalSupMetric (numeratorOf denominatorOf subst_numeratorOf subst_denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def constantTarget (m q : PTm n) :=
  pairT (denominatorOf q) (sequence (var 1) m (embed (normalize (numeratorOf q) one)))

ipra_subst constantTarget [subst_denominatorOf,subst_embed,subst_normalize,subst_numeratorOf]

theorem constant_denominator (m q : PTm n) :
    Γ ⊢[PRAAx] fstT (constantTarget m q) ≐ denominatorOf q := fst_pair _ _

theorem constant_observation (m q i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (sndT (constantTarget m q)) i ≐ embed (normalize (numeratorOf q) one) := by
  let z := embed (normalize (numeratorOf q) one)
  exact (entry_congr (snd_pair (denominatorOf q) (sequence (var 1) m z)) (.eqRefl i)).eqTrans
    (sequence_decode (var 1) (x := z) hi)

theorem constant_target_at (m q i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] target (constantTarget m q) m i ≐ embed q := by
  have f : Γ ⊢[PRAAx] factor (fstT (constantTarget m q)) ≐ factor (denominatorOf q) := by
    ipra_congr (factor (var 0) : PTm 1) with [constant_denominator m q] using [subst_factor]
  exact (TerminalGeneratorMixed.image (constantTarget m q) m i hi).eqTrans
    ((qmul_congr f (constant_observation m q i hi)).eqTrans
      ((divide (denominatorOf q) (numeratorOf q) (denominator_positive q)).eqTrans (embed_recode q)))

#print axioms constant_denominator
#print axioms constant_observation
#print axioms constant_target_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorProjection
