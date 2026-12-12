import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossAllowance

/-! Transport certified row bounds to the largest affordable selected
exponent. The payment proof can use a lower approximation to the place
sum on the original gain mesh, independently of the norm matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianBoundedIntegerExponentialSample (one_cross)
open GaussianBoundedIntegerExponentialStages (expF)
open GaussianEulerPowerChartTimeOrder (order_trans)
open GaussianGammaCanonicalExponent (constantF constant_regular)
open GaussianGammaFiniteApproximantName (exponential_input)
open GaussianNameBounds (U subst_U)
open GaussianNameEquivalence (cross_symm)
open GaussianNamedPositiveExponentialOrder (realOrder)
open GaussianNamedRealOrderTransport (transport)
open GaussianSignedRealExponentialOrder (original_signed_exponential_order)
open PolynomialBisection (zle_refl)
open PrimeRemainderCofinalWeightBase (logNumerator logDenominator)
open RationalArgmin (rationalLE subst_rationalLE)
open RationalGaussianEmbedding (embed subst_embed)
open RationalIntegerNormalization (normalize subst_normalize)
open TerminalCrossCeiling (caps ordered)
open TerminalCrossProduct (conditions)
open TerminalSourceSampledCompletionCovolume (namedCohortCaps)
open TerminalWeightedGramNamedCovolume (singleData)

namespace TerminalCrossMonotone

variable {n : ℕ} {Γ : List (Fm PTm n)}

def stage (r a : PTm n) := singleData r (U constantF (embed a)) (embed a)

theorem exponential (r a b : PTm n) (h : Γ ⊢[PRAAx] rationalLE a b) :
    Γ ⊢[PRAAx] realOrder (expF constantF) (expF constantF) (stage r a) (stage r b) := by
  have same (x : PTm n) := one_cross (Γ := Γ) constantF (succ r) _ (embed x)
    (exponential_input _ _ (constant_regular _)) (by ipra_pos)
  exact transport _ _ _ _ _ _ _ _ (same a) (cross_symm _ _ _ _ (same b))
    (original_signed_exponential_order a b h)

theorem rows (F X c b N k r a a' e e' : PTm n)
    (ha : Γ ⊢[PRAAx] rationalLE a a') (he : Γ ⊢[PRAAx] rationalLE e e')
    (h : Γ ⊢[PRAAx] namedCohortCaps constantF constantF F X c b N k r
      (U constantF (embed a)) (embed a) (U constantF (embed e)) (embed e)) :
    Γ ⊢[PRAAx] namedCohortCaps constantF constantF F X c b N k r
      (U constantF (embed a')) (embed a') (U constantF (embed e')) (embed e') := by
  unfold namedCohortCaps
  ipra_enter [hi] with [ha,he] using [subst_U,subst_embed,subst_rationalLE]
  have pair := h.allOpen.wk.impE hi
  simp only [Syn.shift,subst_U,subst_embed] at pair
  exact .andI (.impI (order_trans _ _ _ _ _ _ (pair.andE₁.wk.impE Prf.hyp0)
    (exponential _ _ _ ha.wk))) (.impI (order_trans _ _ _ _ _ _ (pair.andE₂.wk.impE Prf.hyp0)
      (exponential _ _ _ he.wk)))

theorem table (T c b N k r D m : PTm n) (a a' e e' : ZT n)
    (hD : Γ ⊢[PRAAx] le one D)
    (ha : Γ ⊢[PRAAx] zle a a') (he : Γ ⊢[PRAAx] zle e e')
    (h : Γ ⊢[PRAAx] conditions T c b N k r D m a e) :
    Γ ⊢[PRAAx] conditions T c b N k r D m a' e' := by
  have left := ordered D a a' hD ha
  have right := ordered D e e' hD he
  unfold conditions
  ipra_enter [hi] with [left,right] using [subst_rationalLE,subst_normalize]
  have pair := h.allOpen.wk.impE hi
  exact .andI (rows _ _ _ _ _ _ _ _ _ _ _ left right pair.andE₁)
    (rows _ _ _ _ _ _ _ _ _ _ _ left right pair.andE₂)

#print axioms table

end TerminalCrossMonotone

namespace TerminalCrossCertificate.Model

variable {Γ : List (Fm PTm 1)} (w : Model)

theorem raise_price (s : Witness) (r : PTm 1) (b : ZT 1)
    (hr : Γ ⊢[PRAAx] le one r) (hD : Γ ⊢[PRAAx] le one w.denominator)
    (obs : Γ ⊢[PRAAx] w.observations (w.sample s) r b)
    (price : Γ ⊢[PRAAx] zle (w.exponent (w.sample s) r) (w.norm.ceiling r b).exponent) :
    Γ ⊢[PRAAx] w.observations (w.fullPrice s r b) r b := by
  unfold observations at obs
  ipra_rcases obs as ⟨hb,hc,hk,rows,near⟩
  have bound := TerminalCrossAllowance.greatest r (monus w.k r) _ s.e s.a hr price
  have raised := TerminalCrossMonotone.table s.T s.c s.blocks s.N w.k r w.denominator w.degree
    s.a _ s.e s.e hD bound (zle_refl _) rows
  exact .andI hb (.andI hc (.andI hk (.andI raised near)))

theorem from_payment (s : Witness) (M q r J : PTm 1) (b g : ZT 1)
    (hL : w.weights.baseLogNum = logNumerator M q w.weights.far)
    (hF : w.weights.baseLogDen = logDenominator M w.weights.far)
    (hr : Γ ⊢[PRAAx] le one r)
    (guards : Γ ⊢[PRAAx] (w.norm.ceiling r b).guards)
    (obs : Γ ⊢[PRAAx] w.observations (w.sample s) r b)
    (src : Γ ⊢[PRAAx] w.source M q)
    (price : Γ ⊢[PRAAx] w.payment (w.sample s) r J b g) :
    Γ ⊢[PRAAx] w.observations (w.fullPrice s r b) r b :=
  w.raise_price s r b hr guards.andE₂.andE₂ obs
    (w.affords (w.sample s) M q r J b g hL hF guards src price)

#print axioms raise_price
#print axioms from_payment

end TerminalCrossCertificate.Model
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
