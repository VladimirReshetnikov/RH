import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorObservations

/-! One choice of coordinate precision supplies both the Hankel
rank and the signed trace readback. No rank test is required of
the recovered modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 380000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorIntegral

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_den distance_triangle_same)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open RationalGaussianEmbedding (embed embed_congr)
open RationalIntegerNormalization (integerCode_congr normalize_integer)
open TerminalGeneratorBounds (height positive)
open TerminalGeneratorImages (images caps marks)
open TerminalGeneratorObservations (precision mesh digits comparisonRows reference samples sums)
open TerminalTraceClock (observed comparison)
open TerminalTraceGenerator (pure powers regular)
open TerminalTraceRecovery (trace signed)
open TerminalTraceSamples (close total)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem read (A B T m H i : PTm n) (hH : Γ ⊢[PRAAx] le one H)
    (hi : Γ ⊢[PRAAx] lt i (m+m))
    (h : Γ ⊢[PRAAx] comparison (pure A m) (pure B m) T m (m+m) H one) :
    Γ ⊢[PRAAx] observed T i ≐ embed (trace (powers A m) i) := by
  have e := TerminalTraceClock.read _ _ _ _ _ _ _ _ hH h (le_refl _) hi
  refine embed_congr (Prf.eqTrans ?_ (integerCode_congr e).eqSymm)
  apply normalize_integer _ _ _ (le_refl one)
  apply ZT.derive
  simp only [ZT.toZ_mul,ZT.toZ_ofNat]
  ipra_simps
  ring

theorem near (A B T m H D : PTm n)
    (hH : Γ ⊢[PRAAx] le one H) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] comparison (pure A m) (pure B m) T m (m+m) H one)
    (e : Γ ⊢[PRAAx] close (pure A m) (pure B m) m H one (precision m H D))
    (b : Γ ⊢[PRAAx] reference B T m D) :
    Γ ⊢[PRAAx] TerminalGeneratorHankel.close A m D := by
  unfold TerminalGeneratorHankel.close
  ipra_enter [hi] with [hH,hD,h,e,b]
  ipra_scope i sh Δ shifting [A,B,T,m,H,D]
  have h2 := positive_product _ _ Common.one_le_two hD
  have s := sums A' B' m' H' D' i hH hD hi e
  ipra_specialize b at i as ref with [hi] using [reference]
  have d := distance_triangle_same _ _ _ _ _ _ h2 s ref
  exact distance_congr (.eqRefl _) (read _ _ _ _ _ _ hH hi h) (.eqRefl _) (.eqRefl _)
    (distance_radius_mono _ _ _ _ _ _ h2 hD (by ipra_le 0) d)

theorem recover (X Y F T m k R Q : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hQ : Γ ⊢[PRAAx] le one Q)
    (hx : Γ ⊢[PRAAx] caps X m k R) (hy : Γ ⊢[PRAAx] caps Y m k R)
    (hf : Γ ⊢[PRAAx] marks X F m k Q)
    (he : Γ ⊢[PRAAx] comparisonRows X Y m k (mesh m k R Q (digits m (height k R Q) Q)))
    (b : Γ ⊢[PRAAx] reference (images Y m k R Q) T m (digits m (height k R Q) Q)) :
    let A := images X m k R Q
    let B := images Y m k R Q
    Γ ⊢[PRAAx] regular A m ⋏ comparison (pure A m) (pure B m) T m (m+m) (height k R Q) one := by
  intro A B
  let H := height k R Q
  let D := digits m H Q
  have hH : Γ ⊢[PRAAx] le one H := positive_product _ _ (positive _ _ _) hR
  have h8 : Γ ⊢[PRAAx] le (num 8) D := le_add_right _ _
  have hD := le_trans (by ipra_pos : Γ ⊢[PRAAx] le one (num 8)) h8
  have hp := positive_product _ _ Common.one_le_two hD
  have hC : Γ ⊢[PRAAx] le one (TerminalTraceClock.denominator m H one) := Common.one_le_succ _
  have p : Γ ⊢[PRAAx] le (TerminalTraceClock.denominator m H one) (precision m H D) :=
    le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left _ hp)
  have c : Γ ⊢[PRAAx] comparison (pure A m) (pure B m) T m (m+m) H one := by
    refine .andI (samples X Y m k R Q _ _ hx hy hC p he) ?_
    have pay : Γ ⊢[PRAAx] le (num 8) (two*D) := by ipra_le 2*sl h8 + 8
    ipra_enter [hi] with [pay]
    exact distance_radius_mono_den (by ipra_pos) pay (b.allOpen.wk.impE hi)
  have s := samples X Y m k R Q _ _ hx hy (le_trans hC p) (le_refl _) he
  exact .andI (TerminalGeneratorRank.of_tuples X F m k R Q D hR hQ hx hf
    (le_add_left _ _) (near A B T m H D hH hD c s b)) c

#print axioms recover

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorIntegral
