import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossNorm
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicExactEmbeddingCap

/-! Test the multiplication norm by evaluating its defining scalar
polynomial on the actual monic solver's samples. Each evaluation is
compared with one crossed Gram determinant. The precision includes
the product error and the inverse Vandermonde cost, so only one
table of row comparisons is required. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCharacteristicRootSlackProduct (productSlack)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianExactMonicSampleBounds (samples)
open GaussianExactMonicSampleSeparation (bezoutIdentity)
open GaussianPolynomialMonicNorm (input)
open GaussianRationalFiniteUpperProduct (factorsBounded)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSlackRemoval (precision slack slack_removal_at)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianScalarListedDiagonal (listBody)
open RationalGaussianEmbedding (embed)
open RationalMonicEmbeddingDiagonal (sampledValues)
open RationalMonicExactEmbeddingCap (polynomial stageDenominator norm_slack_at_exact_samples)
open RationalMonicScalarNorm (norm norm_embedding)
open TerminalCompletionExponential (completionExponent)
open TerminalCrossCeiling (numerator denominator)
open TerminalCrossProduct (conditions term subst_numerator subst_denominator subst_completionExponent)

namespace TerminalCrossEmbeddings

variable {n : ℕ} {Γ : List (Fm PTm n)}

def observations (T c b N k m Y t K : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift m) ⟶ distanceBounded (inst2 listBody (var 0) (Syn.shift Y))
    (term (Syn.shift T) (Syn.shift c) (Syn.shift b) (Syn.shift N) (Syn.shift k) (var 0))
    (Syn.shift K) (unit (Syn.shift t)))

private theorem estimate (x y U V K D : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hD : Γ ⊢[PRAAx] le one D)
    (near : Γ ⊢[PRAAx] distanceBounded x y K D)
    (cap : Γ ⊢[PRAAx] GaussianRationalMetric.bounded y U V) :
    Γ ⊢[PRAAx] GaussianRationalMetric.bounded x (U*D+K*V) (V*D) := by
  ipra_metric_chain [near, cap]

theorem estimated (T c b N k r D p m Y t K : PTm n) (a e v : ZT n)
    (hb : Γ ⊢[PRAAx] le one b) (hc : Γ ⊢[PRAAx] le one c)
    (hr : Γ ⊢[PRAAx] le r k) (hD : Γ ⊢[PRAAx] le one D)
    (hV : Γ ⊢[PRAAx] le one (denominator D p v))
    (hv : Γ ⊢[PRAAx] zle (completionExponent k r a e) v)
    (h : Γ ⊢[PRAAx] conditions T c b N k r D m a e)
    (near : Γ ⊢[PRAAx] observations T c b N k m Y t K) :
    let U := numerator D p v
    let V := denominator D p v
    Γ ⊢[PRAAx] factorsBounded listBody m Y (U*unit t+K*V) (V*unit t) := by
  dsimp only
  unfold factorsBounded
  ipra_enter [hi] with [hb,hc,hr,hD,hV,hv]
    using [subst_completionExponent,subst_numerator,subst_denominator,subst_unit]
  ipra_scope i sh Δ shifting [c,b,N,k,r,D,p,t]
  have row := h.allOpen.wk.impE hi
  exact estimate _ _ _ _ _ _ hV (unit_positive t') (near.allOpen.wk.impE hi)
    (TerminalCrossCeiling.bound _ _ _ c' b' N' k' r' D' p' _ _ _ hb hc hr hD hv row.andE₁ row.andE₂)

theorem remove (x U V C t : PTm n) (hV : Γ ⊢[PRAAx] le one V)
    (h : Γ ⊢[PRAAx] slack x U V C (precision x U V C+t)) :
    Γ ⊢[PRAAx] GaussianRationalMetric.bounded x U V := by
  let s := precision x U V C
  have hs : Γ ⊢[PRAAx] le (unit s) (unit (s+t)) :=
    GaussianFactorBudget.power_monotone_length _ _ _ (le_succ_self one) (le_add_right _ _)
  apply slack_removal_at x U V C hV
  exact GaussianCoefficientNameBounds.bounded_radius_mono x (U*unit (s+t)+C*V) (V*unit (s+t))
    (U*unit s+C*V) (V*unit s)
    (Common.one_le_mul _ _ hV (unit_positive (s+t))) (Common.one_le_mul _ _ hV (unit_positive s))
    (by ipra_le 𝔞 (C*V*V)*sl hs) h

def query (F G m U V B K : PTm n) :=
  precision (embed (norm F G m)) (pw U m) (pw V m) (one+productSlack U V K m)+
    binaryLength (K*B+two*pw B m)

theorem paid (F G m U V B K : PTm n) :
    Γ ⊢[PRAAx] le (K*B+two*pw B m) (unit (query F G m U V B K)) :=
  le_trans (binary_length_correct _).andE₁
    (GaussianFactorBudget.power_monotone_length _ _ _ (le_succ_self one) (le_add_left _ _))

def roots (F G P Q m U V B K : PTm n) :=
  samples (polynomial F m) m (stageDenominator F G P Q m U V K (query F G m U V B K))

end TerminalCrossEmbeddings

namespace TerminalOrbitCeiling.Data

open TerminalCrossEmbeddings (query roots estimated observations)

variable {Γ : List (Fm PTm 1)} (z : Data)

def sampleClock (B K : PTm 1) := query z.F z.G z.degree z.top z.bottom B K

def sampleRoots (P Q B K : PTm 1) := roots z.F z.G P Q z.degree z.top z.bottom B K

def comparisons (P Q B K T c b N k : PTm 1) :=
  observations T c b N k z.degree (sampledValues z.G z.degree (z.sampleRoots P Q B K)) (z.sampleClock B K) K

theorem determinant_of_embeddings (P Q B K T c b N k r : PTm 1) (a e : ZT 1)
    (shape : Γ ⊢[PRAAx] input z.F z.G z.degree zero zero)
    (bezout : Γ ⊢[PRAAx] bezoutIdentity (polynomial z.F z.degree) P Q)
    (hb : Γ ⊢[PRAAx] le one b) (hc : Γ ⊢[PRAAx] le one c)
    (hr : Γ ⊢[PRAAx] le r k) (hD : Γ ⊢[PRAAx] le one z.denominator)
    (hv : Γ ⊢[PRAAx] zle (completionExponent k r a e) z.exponent)
    (h : Γ ⊢[PRAAx] conditions T c b N k r z.denominator z.degree a e)
    (near : Γ ⊢[PRAAx] z.comparisons P Q B K T c b N k) :
    Γ ⊢[PRAAx] z.determinant := by
  have hp := z.positive hD
  have caps := estimated T c b N k r z.denominator z.clock z.degree _ (z.sampleClock B K) K
    a e z.exponent hb hc hr hD hp hv h near
  have stage := norm_slack_at_exact_samples z.F z.G P Q z.degree z.top z.bottom K (z.sampleClock B K)
    shape hp bezout caps
  exact bound_congr (norm_embedding z.F z.G z.degree) (.eqRefl _) (.eqRefl _)
    (TerminalCrossEmbeddings.remove _ _ _ _ _ (pw_one_le hp z.degree) stage)

#print axioms TerminalCrossEmbeddings.estimated
#print axioms determinant_of_embeddings

end TerminalOrbitCeiling.Data

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
