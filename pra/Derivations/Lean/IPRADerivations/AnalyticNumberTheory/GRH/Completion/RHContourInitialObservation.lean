import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInitialTransfer
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInitialRetiming
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinBarrierChart

/-! Replace the power and logarithm observation clock of the prime
transform. Keep the quadrature nodes unchanged and recompute only
the harmonic mesh and its factorial horizon. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialObservation

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerIntegrandName (coefficient powerF powerData power_regular)
open GaussianEulerPowerIncrement (point)
open GaussianExponentialReference (unit_monotone)
open GaussianGammaEulerHeadShift (shifted)
open GaussianNameEquivalence (point_at)
open GaussianRationalDistanceOrder (distance_congr distance_two_errors distance_triangle_same
  distance_radius_mono distance_radius_mono_same)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (distance_mul_left distance_mul_left_one)
open GaussianRationalSyntheticBounds (natCode)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrimeRemainderDyadicCutoffBound (right_cutoff_bounds)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen integerCutoff)
open PrimeRemainderMellinDirichletPrefix (panels)
open PrimeRemainderMellinPrimeTranspose (nodeBody node_body_at nodePrime)
open RHContourInitialRetiming (ready replace prefix_distance)
open RHContourInitialTransfer (source funded)
open RHContourMellinFactor (bounded_power)
open RHContourMellinWindow (subst_nodeDen)
open RHContourShortCompare (spectralPoint)
open RationalArgmin (rationalLE)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cost (L : PTm n) := two*(L+num 4)*two+two*(succ (unit L)*num 4)
def bits (L m : PTm n) := binaryLength (unit L*cost L)+m
ipra_subst PrimeRemainderMellinDirichletPrefix.panels [subst_nodeDen]
ipra_subst cost
ipra_subst bits

private theorem product (w D a b p q m A F k L : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b a)
    (hp : Γ ⊢[PRAAx] le m p) (hq : Γ ⊢[PRAAx] le m q) (hk : Γ ⊢[PRAAx] le k (unit L))
    (left : Γ ⊢[PRAAx] rationalLE (fstT (coefficient w D)) (natCode zero))
    (cap : Γ ⊢[PRAAx] bounded A (two*(L+num 4)) b)
    (close : Γ ⊢[PRAAx] distanceBounded A F (succ k*num 4) (b*unit m)) :
    Γ ⊢[PRAAx] distanceBounded (qmul (point p w D a b) A) (qmul (point q w D a b) F)
      (cost L) (b*unit m) := by
  have hu := unit_positive (Γ := Γ) m
  have hU := Common.one_le_mul _ _ hb hu
  have regular := power_regular w D a b (.andI hD (.andI (le_trans hb hab) hb))
  have near := distance_two_errors _ _ _ _ _ (unit_positive _) (unit_positive _) hu
    (unit_monotone hp) (unit_monotone hq) (point_at powerF (powerData w D a b) p q regular)
  have first := distance_congr (qmul_commutative _ _) (qmul_commutative _ _) (.eqRefl _) (.eqRefl _)
    (distance_mul_left hb hu cap near)
  have last := distance_mul_left_one hU (bounded_power q w D a b hD hb hab left) close
  exact distance_radius_mono_same hU (by ipra_le! with [hk] using [cost])
    (distance_triangle_same _ _ _ _ _ _ hU first last)

variable (g : Grid) (P : PTm 1)

def mesh := GammaEulerConstantName.mesh P
def height := mesh P*pw two (two*(two*g.source.cutoff))
def timed : Grid := { g with logClock := P, source := replace g.source (mesh P) (height g P) }

theorem mesh_read (x : PTm n) : scalarAt (mesh P) x = GammaEulerConstantName.mesh (scalarAt P x) := by
  simp [mesh,GammaEulerConstantName.mesh,scalarAt]

theorem height_read (x : PTm n) : scalarAt (height g P) x =
    GammaEulerConstantName.mesh (scalarAt P x)*pw two (two*(two*scalarAt g.source.cutoff x)) := by
  simp [height,mesh,GammaEulerConstantName.mesh,scalarAt,pw]

theorem paid (k x L r m : PTm n) (h : Γ ⊢[PRAAx] source g k x L r)
    (hp : Γ ⊢[PRAAx] le m (scalarAt g.logClock x)) (hq : Γ ⊢[PRAAx] le m (scalarAt P x)) :
    Γ ⊢[PRAAx] ready g.source (mesh P) (height g P) x (scalarAt g.logClock x) (scalarAt P x) m := by
  let C := scalarAt g.source.cutoff x
  have step : Γ ⊢[PRAAx] le C (pw two (two*(two*C))) :=
    le_trans (by ipra_le!) (RationalClosure.succ_le_two_pow _)
  unfold source at h
  ipra_rcases h as ⟨_,_,_,hm,hh,_⟩
  unfold ready
  rw [mesh_read,height_read]
  exact .andI hp (.andI hq (.andI hm (.andI (.eqRefl _) (.andI
    (le_congr (congrMul hm (.eqRefl _)) (.eqRefl _) (le_trans (mul_le_mul_left _ step) hh))
    (mul_le_mul_left _ step)))))

variable (z B : PTm 1)

theorem row (i k x L r m a b j : PTm n) (h : Γ ⊢[PRAAx] source g k x L r)
    (hi : Γ ⊢[PRAAx] lt i (panels g (succ (unit k)) x))
    (hp : Γ ⊢[PRAAx] le m (scalarAt g.logClock x)) (hq : Γ ⊢[PRAAx] le m (scalarAt P x))
    (hb : Γ ⊢[PRAAx] le one b)
    (hz : Γ ⊢[PRAAx] scalarAt z x ≐ spectralPoint a b j) (hB : Γ ⊢[PRAAx] scalarAt B x ≐ b*b) :
    Γ ⊢[PRAAx] distanceBounded (inst2 (nodeBody g g.logClock z B) i x)
      (inst2 (nodeBody (timed g P) P z B) i x) (cost L) (nodeDen g x*unit m) := by
  let A := nodeNum g i x
  let D := nodeDen g x
  let K := integerCutoff g i x
  let T := succ (unit k)
  have hD : Γ ⊢[PRAAx] le one D := unit_positive _
  have hA : Γ ⊢[PRAAx] le D A := le_add_right _ _
  have last := RHContourRowBound.before g i T x (Common.one_le_succ _) h.andE₁ hi
  have hk : Γ ⊢[PRAAx] le K (scalarAt g.source.cutoff x) := le_trans
    (Division.quo_lt_of_lt_mul (Common.pos_of_one_le hD) (le_congr (.eqRefl _) (mul_comm T D) last)) h.andE₂.andE₁
  have endpt := le_congr (.eqRefl _) (mul_comm _ _) (right_cutoff_bounds (Γ := Γ) A D hD).andE₂.andE₁
  have cap := RHContourInitialMass.bound g A D K x L (le_trans hD hA) hD hk endpt
    (funded g k x L r h).andE₂.andE₂.andE₁
  have close := prefix_distance g.source (mesh P) (height g P) x A D K _ _ m
    (paid g P k x L r m h hp hq) (le_trans hD hA) hD hk
  have left : Γ ⊢[PRAAx] rationalLE (fstT (coefficient (shifted (scalarAt z x) (scalarAt B x))
      (scalarAt B x))) (natCode zero) := by
    ipra_rw [hz,hB]
    exact RHContourMellinBarrierChart.nonpositive_exponent a b j hb
  rw [node_body_at,node_body_at]
  exact product _ _ A D _ _ m _ _ K L (le_congr (.eqRefl _) hB.eqSymm (Common.one_le_mul _ _ hb hb))
    hD hA hp hq (le_trans hk h.andE₂.andE₂.andE₁) left cap close

theorem compare (k x L r m a b j : PTm n) (h : Γ ⊢[PRAAx] source g k x L r)
    (hp : Γ ⊢[PRAAx] le (bits L m) (scalarAt g.logClock x)) (hq : Γ ⊢[PRAAx] le (bits L m) (scalarAt P x))
    (hb : Γ ⊢[PRAAx] le one b)
    (hz : Γ ⊢[PRAAx] scalarAt z x ≐ spectralPoint a b j) (hB : Γ ⊢[PRAAx] scalarAt B x ≐ b*b) :
    let N := panels g (succ (unit k)) x
    Γ ⊢[PRAAx] distanceBounded (sum (nodeBody g g.logClock z B) N x)
      (sum (nodeBody (timed g P) P z B) N x) one (unit m) := by
  intro N
  let D := nodeDen g x
  have hd : Γ ⊢[PRAAx] le one D := unit_positive _
  have steps := le_trans (le_succ_self (unit k)) (le_trans h.andE₂.andE₁ h.andE₂.andE₂.andE₁)
  have width : Γ ⊢[PRAAx] le N (unit L*D) :=
    le_congr (RHContourInitialPrime.count_eq g k x).eqSymm (.eqRefl _) (mul_le_mul_right D steps)
  have costPaid : Γ ⊢[PRAAx] le ((unit L*cost L)*unit m) (unit (bits L m)) :=
    le_congr (.eqRefl _) (pw_add two _ _).eqSymm (mul_le_mul_right _ (binary_length_correct _).andE₁)
  refine distance_radius_mono _ _ (N*cost L) (D*unit (bits L m)) _ _ (Common.one_le_mul _ _ hd
    (unit_positive _)) (unit_positive _) ?_ ?_
  · exact le_trans (mul_le_mul_right _ (mul_le_mul_right _ width)) (le_congr (by ipra_ring)
      (one_mul _).eqSymm (mul_le_mul_left D costPaid))
  dsimp only [N,D] at hd ⊢
  ipra_qsum_dist (cost L) (nodeDen g x*unit (bits L m)) [hi] with [h,hp,hq,hb,hz,hB,hd] using
    [subst_panels,subst_nodeDen,subst_scalarAt,RHContourShortCompare.subst_spectralPoint]
  ipra_scope i sh Δ shifting [k,x,L,r,m,a,b,j]
  exact row g P z B i k' x' L' r' (bits L' m') a' b' j' h hi hp hq hb hz hB

#print axioms paid
#print axioms row
#print axioms compare

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialObservation
