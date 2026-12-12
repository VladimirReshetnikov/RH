import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorRank

/-! Propagate the coordinate sampling precision to the ordered
generator images, then to all their power sums. The second list
uses the same embedding labels, at a reference precision where
the integral traces can be identified. -/

set_option autoImplicit false
set_option maxHeartbeats 380000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorObservations

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_den distance_triangle_same)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalReciprocal (qone_bounded)
open GaussianRationalSyntheticDivision (qone)
open RationalGaussianEmbedding (embed embed_congr)
open RationalIntegerNormalization (integerCode_congr normalize_integer)
open TerminalGeneratorBounds (factor height errors positive)
open TerminalGeneratorImages (images caps marks lookup size)
open TerminalTraceClock (observed comparison)
open TerminalTraceGenerator (pure pure_at powers regular)
open TerminalTraceRecovery (trace signed)
open TerminalTraceSamples (close near total total_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def digits (m H Q : PTm n) := num 8 + TerminalGeneratorRank.denominator m H Q
def precision (m H D : PTm n) := TerminalTraceClock.denominator m H one * (two*D)
def mesh (m k R Q D : PTm n) := factor k R Q * precision m (height k R Q) D

def comparisonRows (X Y m k B : PTm n) := Fm.all (lt (var 0) (Syn.shift m) ⟶
  errors (entry (Syn.shift X) (var 0)) (entry (Syn.shift Y) (var 0)) (Syn.shift k) (Syn.shift B))

def reference (B T m D : PTm n) := Fm.all (lt (var 0) (Syn.shift m+Syn.shift m) ⟶
  distanceBounded (total (pure (Syn.shift B) (Syn.shift m)) (Syn.shift m) (var 0))
    (observed (Syn.shift T) (var 0)) one (two*Syn.shift D))

ipra_subst digits
ipra_subst precision
ipra_subst mesh
ipra_subst comparisonRows [Syn.subst_shift,Syn.shift_subst]
ipra_subst reference [Syn.subst_shift,Syn.shift_subst]

theorem at_image (X Y m k R Q D i : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hi : Γ ⊢[PRAAx] lt i m)
    (h : Γ ⊢[PRAAx] comparisonRows X Y m k (factor k R Q*D)) :
    Γ ⊢[PRAAx] distanceBounded (entry (images X m k R Q) i) (entry (images Y m k R Q) i) one D := by
  ipra_specialize h at i as e with [hi] using [comparisonRows]
  have hB := positive_product _ _ (positive (Γ := Γ) k R Q) hD
  have bound := TerminalGeneratorBounds.error _ _ _ R Q _ hB e
  exact distance_congr (lookup X m k R Q i hi).eqSymm (lookup Y m k R Q i hi).eqSymm
    (.eqRefl _) (.eqRefl _) (distance_radius_mono _ _ _ _ _ _ hB hD (by ipra_le 0) bound)

theorem samples (X Y m k R Q D C : PTm n)
    (hx : Γ ⊢[PRAAx] caps X m k R) (hy : Γ ⊢[PRAAx] caps Y m k R)
    (hC : Γ ⊢[PRAAx] le one C) (hD : Γ ⊢[PRAAx] le C D)
    (h : Γ ⊢[PRAAx] comparisonRows X Y m k (factor k R Q*D)) :
    Γ ⊢[PRAAx] close (pure (images X m k R Q) m) (pure (images Y m k R Q) m)
      m (height k R Q) one C := by
  unfold close
  ipra_enter [hi] with [hx,hy,hC,hD,h]
  ipra_scope i sh Δ shifting [X,Y,m,k,R,Q,D,C]
  let A := images X' m' k' R' Q'
  let B := images Y' m' k' R' Q'
  ipra_rw [pure_at A m' i hi, pure_at B m' i hi] using [TerminalTraceSamples.subst_near]
  unfold near
  ipra_rw [fst_pair (entry A i) qone,snd_pair (entry A i) qone,
    fst_pair (entry B i) qone,snd_pair (entry B i) qone]
  have d := at_image X' Y' m' k' R' Q' D' i (le_trans hC hD) hi h
  exact .andI (size _ _ _ _ _ _ hx hi) (.andI (size _ _ _ _ _ _ hy hi) (.andI qone_bounded
    (.andI (distance_radius_mono_den hC hD d)
      (GaussianRationalDistanceOrder.distance_radius_mono_same hC (zero_le _) (distance_refl_zero _ _ hC)))))

theorem sums (A B m H D i : PTm n) (hH : Γ ⊢[PRAAx] le one H) (hD : Γ ⊢[PRAAx] le one D)
    (hi : Γ ⊢[PRAAx] lt i (m+m))
    (h : Γ ⊢[PRAAx] close (pure A m) (pure B m) m H one (precision m H D)) :
    Γ ⊢[PRAAx] distanceBounded (total (pure A m) m i) (total (pure B m) m i) one (two*D) := by
  have hp := positive_product _ _ Common.one_le_two hD
  have hB : Γ ⊢[PRAAx] le one (precision m H D) := positive_product _ _ (Common.one_le_succ _) hp
  have cost := TerminalTraceClock.sufficient m H one i hH hi
  have room : Γ ⊢[PRAAx] le (m*TerminalTraceSamples.cost H one i) (TerminalTraceClock.denominator m H one) := by
    unfold TerminalTraceSamples.mesh at cost
    ipra_le sl cost + 7*sl (zero_le (m*TerminalTraceSamples.cost H one i))
  refine distance_radius_mono _ _ _ _ _ _ hB hp ?_ (total_bound _ _ _ _ _ _ _ hB h)
  exact le_congr (.eqRefl _) (one_mul _).eqSymm (mul_le_mul_right _ room)

#print axioms samples
#print axioms sums

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorObservations
