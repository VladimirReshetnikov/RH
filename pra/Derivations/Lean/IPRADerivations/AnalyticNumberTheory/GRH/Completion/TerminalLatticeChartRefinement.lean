import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartLabels

/-! Compute the length and accuracy of the second table from the
first generator samples alone. A single estimate of the long power
sums supplies both the original trace readback and the fine survey. -/

set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.Signum (sg)
open Primes (prime)
open RationalPrimeValuation (nonzero value subst_nonzero subst_value)
open RationalSupMetric (numeratorOf)
open TerminalNewtonPrefix (subst_zle)

variable {n : ℕ} {Γ : List (Fm PTm n)}


open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalDistanceOrder
  (distance_congr distance_symmetric distance_radius_mono_den norm_from_distance_same)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalSeparatedDeflation (separation separationFrom separated_at)
open TerminalGeneratorGap (divisor transport)
open TerminalGeneratorHankel (images)
open TerminalTraceGenerator (pure pure_at)
open TerminalTraceClock (comparison)
open TerminalGeneratorSchedule (traces)
open RationalIntegerNormalization (normalize normalize_integer)
open RationalGaussianEmbedding (embed_congr)
open TerminalTraceRecovery (trace signed)

def coarse (A m : PTm n) := TerminalTraceGenerator.powers A m
def request (A m H Q : PTm n) := num 8 + accuracy (coarse A m) m (one+H) (divisor Q)

def refinement (A B T m H Q D : PTm n) := length B ≐ m ⋏ labels A B m (resolution m H Q) ⋏
  le (request A m H Q) D ⋏ tracks B T m (horizon (coarse A m) m) D

ipra_subst coarse
ipra_subst request
ipra_subst refinement

private theorem normalize_signed (T i : PTm n) :
    Γ ⊢[PRAAx] normalize (signed T i) one ≐ trace T i :=
  normalize_integer (signed T i) (signed T i) one (le_refl one) (ZT.derive (by simp only [ZT.toZ_mul,ZT.toZ_ofNat]; ipra_simps; ring))

private theorem covers_pair (U m i : PTm n) (hi : Γ ⊢[PRAAx] lt i (m+m)) :
    Γ ⊢[PRAAx] le i (horizon U m) := by
  unfold horizon spanLength
  ipra_le sl (le_of_lt hi) + sl (zero_le (succ m * depth U m + m))

theorem coarse_comparison (A B T m H Q D : PTm n)
    (b : Γ ⊢[PRAAx] images A m H)
    (h : Γ ⊢[PRAAx] refinement A B T m H Q D) :
    Γ ⊢[PRAAx] comparison (pure A m) (pure B m) T m (m+m) (one+H) one := by
  have a := h.andE₂
  have h8 : Γ ⊢[PRAAx] le (num 8) D := le_trans (le_add_right _ _) a.andE₂.andE₁
  have e := a.andE₂.andE₂
  refine .andI (labelled_samples _ _ _ _ _ b a.andE₁) ?_
  ipra_enter [hi] with [h8,e]
  ipra_scope i sh Δ shifting [A,T,m]
  have j := covers_pair (coarse A' m') m' i hi
  ipra_specialize e at i as f with [j] using [tracks]
  exact distance_congr (.eqRefl _) (embed_congr (normalize_signed T' i).eqSymm) (.eqRefl _) (.eqRefl _)
    (distance_radius_mono_den (by ipra_pos) h8 f)

theorem refined_survey (A B T m H Q D L : PTm n) (g : Γ ⊢[PRAAx] traces A m H Q L)
    (h : Γ ⊢[PRAAx] refinement A B T m H Q D) :
    Γ ⊢[PRAAx] checkedSurvey B T m (one+H) (divisor Q) D ⋏ extendsTrace (coarse A m) T m := by
  unfold traces at g
  ipra_rcases g as ⟨ha,_,hQ,b,sep,_⟩
  have ext := generator_extends _ _ _ _ _ _ (le_add_right _ _) (coarse_comparison _ _ _ _ _ _ _ b h)
  unfold refinement at h
  ipra_rcases h as ⟨hb,d,pay,e⟩
  have late : Γ ⊢[PRAAx] lt (two*Q) (resolution m H Q) := le_add_right _ _
  have u := labelled_gap _ _ _ _ _ ha hb hQ sep late d
  have v := labelled_height _ _ _ _ _ (le_trans (Common.one_le_succ _) late) b d
  have p : Γ ⊢[PRAAx] le (accuracy (coarse A m) m (one+H) (divisor Q)) D :=
    le_trans (le_add_left _ _) pay
  change Γ ⊢[PRAAx] extendsTrace (coarse A m) T m at ext
  ipra_rw [prefix_horizon _ _ _ ext] at e
  have a := le_congr (prefix_accuracy _ _ _ (one+H) (divisor Q) ext) (.eqRefl _) p
  refine .andI ?_ ext
  exact .andI hb (.andI (le_add_right _ _) (.andI (TerminalGeneratorGap.positive _ hQ)
    (.andI v (.andI u (.andI a e)))))

#print axioms coarse_comparison
#print axioms refined_survey

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart
