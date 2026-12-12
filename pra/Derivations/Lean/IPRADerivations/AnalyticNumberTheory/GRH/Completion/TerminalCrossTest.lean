import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossObservation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossFinite

/-! Bound both completion cohorts at one common exponential observation.
The two finite loops inspect the actual table and the actual row norms.
There is no quantification over the precision of a real comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 4800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianBoundedIntegerExponentialStages (expF)
open GaussianGammaCanonicalExponent (constantF constant_regular)
open GaussianGammaFiniteApproximantName (exponential_input)
open GaussianNameBounds (U)
open GaussianNamedPositiveExponentialOrder (realOrder)
open RationalGaussianEmbedding (embed)
open RationalIntegerNormalization (normalize)
open TerminalCrossObservation (test order)
open TerminalSourceShortNorm (sourceShortNorm)
open TerminalWeightedGramNamedCovolume (singleData)

namespace TerminalCrossTest

variable {n : ℕ} {Γ : List (Fm PTm n)}

def observed (v t y p : PTm n) :=
  test (expF constantF) v (singleData t (U constantF y) y) p

def rows (F X c b N k r p y z : PTm n) : Fm PTm n :=
  let v := embed (sourceShortNorm (Syn.shift F) (Syn.shift X) (Syn.shift c) (Syn.shift b)
    (Syn.shift N) (Syn.shift k) (var 0))
  .all (lt (var 0) (Syn.shift k) ⟶
    ((lt (var 0) (Syn.shift r) ⟶ observed v (Syn.shift r) (Syn.shift y) (Syn.shift p)) ⋏
      (le (Syn.shift r) (var 0) ⟶ observed v (monus (Syn.shift k) (Syn.shift r)) (Syn.shift z) (Syn.shift p))))

def side (F X c b N k r D p : PTm n) (a e : ZT n) :=
  rows F X c b N k r p (embed (normalize a D)) (embed (normalize e D))

def pair (T c b N k r D p i : PTm n) (a e : ZT n) :=
  let u := entry T i
  side (fstT u) (fstT (sndT u)) c b N k r D p a e ⋏
  side (fstT u) (sndT (sndT u)) c b N k r D p a e

def table (T c b N k r D p m : PTm n) (a e : ZT n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift m) ⟶ pair (Syn.shift T) (Syn.shift c) (Syn.shift b)
    (Syn.shift N) (Syn.shift k) (Syn.shift r) (Syn.shift D) (Syn.shift p) (var 0)
    (a.subst (fun i => var i.succ)) (e.subst (fun i => var i.succ)))

theorem cap (v t y p : PTm n) (h : Γ ⊢[PRAAx] observed v t y p) :
    Γ ⊢[PRAAx] realOrder constantF (expF constantF) v (singleData t (U constantF y) y) := by
  have input := exponential_input (Γ := Γ) constantF y (constant_regular _)
  have scaled := GaussianBoundedIntegerExponentialSample.stage_input _ (succ t) one _ _ input (by ipra_pos)
  exact order _ _ _ p (GaussianRadiusExponentialName.name_regular _ _ _ scaled) h

theorem named (F X c b N k r p y z : PTm n) (h : Γ ⊢[PRAAx] rows F X c b N k r p y z) :
    Γ ⊢[PRAAx] TerminalSourceSampledCompletionCovolume.namedCohortCaps constantF constantF
      F X c b N k r (U constantF y) y (U constantF z) z := by
  unfold TerminalSourceSampledCompletionCovolume.namedCohortCaps
  ipra_enter [hi] using [GaussianNameBounds.subst_U]
  have row := h.allOpen.wk.impE hi
  exact .andI (.impI (cap _ _ _ _ (row.andE₁.wk.impE Prf.hyp0)))
    (.impI (cap _ _ _ _ (row.andE₂.wk.impE Prf.hyp0)))

theorem conditions (T c b N k r D p m : PTm n) (a e : ZT n)
    (h : Γ ⊢[PRAAx] table T c b N k r D p m a e) :
    Γ ⊢[PRAAx] TerminalCrossProduct.conditions T c b N k r D m a e := by
  unfold TerminalCrossProduct.conditions
  ipra_enter [hi]
  have both := h.allOpen.wk.impE hi
  exact .andI (named _ _ _ _ _ _ _ _ _ _ both.andE₁) (named _ _ _ _ _ _ _ _ _ _ both.andE₂)

#print axioms conditions

end TerminalCrossTest

namespace TerminalCrossCertificate.Model

variable {Γ : List (Fm PTm 1)} (w : Model)

def inspections (s : Sample) (r p : PTm 1) (b : ZT 1) :=
  let z := w.norm.ceiling r b
  le one s.blocks ⋏ le one s.c ⋏ le r w.k ⋏
    TerminalCrossTest.table s.T s.c s.blocks s.N w.k r w.denominator p w.degree s.a s.e ⋏
    z.matrixTests s.P s.Q (z.margin s.U s.V (w.error s)) w.matrix w.k w.d s.E s.T s.c s.blocks s.N

theorem observed (s : Sample) (r p : PTm 1) (b : ZT 1)
    (h : Γ ⊢[PRAAx] w.inspections s r p b) : Γ ⊢[PRAAx] w.observations s r b := by
  unfold inspections at h
  ipra_rcases h as ⟨hb,hc,hr,caps,near⟩
  exact .andI hb (.andI hc (.andI hr (.andI (TerminalCrossTest.conditions _ _ _ _ _ _ _ _ _ _ _ caps) near)))

#print axioms observed

end TerminalCrossCertificate.Model
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
