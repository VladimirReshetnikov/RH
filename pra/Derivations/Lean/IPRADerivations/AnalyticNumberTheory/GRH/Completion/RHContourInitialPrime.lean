import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInitialBlocks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInitialMass
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInitialShift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRowBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourShortCompare

/-! Stability of the actual prime transform on the initial disk.
The common rational mesh has 2^k complete intervals. Each dyadic
block costs only one harmonic mass times the spectral error. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialPrime

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalFiniteSum (sum sum_index_congr)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianGammaEulerHeadShift (shifted)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (distance_mul_left)
open PrimeRemainderDyadicCutoffBound (right_cutoff_bounds)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen integerCutoff)
open PrimeRemainderMellinDirichletPrefix (panels)
open PrimeRemainderMellinPrimeTranspose (nodeBody node_body_at nodePrime)
open RetainedHorizontalContourGeometry (point)
open RHContourInitialBlocks (rows dyadic)
open RHContourInitialMass (height)
open RHContourInitialPower (resolution)
open RHContourInitialShift (left change)
open RHContourMellinGrid (ready)
open RHContourMellinTaylor (order)
open RHContourMellinWindow (subst_nodeDen)
open RHContourShortCompare (spectralPoint)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)} (g : Grid)

def count (k x : PTm n) := unit k*nodeDen g x
def rowCost (L : PTm n) := two*(L+num 4)*num 18

def budget (k x L m : PTm n) : Fm PTm n :=
  let p := scalarAt g.logClock x
  scalarAt g.offset x ≐ zero ⋏ le (succ (unit k)) (scalarAt g.source.cutoff x) ⋏
  height g x L ⋏ ready g (count g k x) x (order one L m) one L m ⋏
  le m p ⋏ le (two*(unit L+one)*unit m) (unit p)

ipra_subst count [subst_nodeDen]
ipra_subst rowCost
ipra_subst budget [subst_scalarAt]

theorem count_eq (k x : PTm n) :
    Γ ⊢[PRAAx] panels g (succ (unit k)) x ≐ count g k x :=
  congrMul (pred_succ _) (.eqRefl _)

variable (z B z' B' : PTm 1)

def pair (x a b j a' b' j' : PTm n) : Fm PTm n :=
  scalarAt z x ≐ spectralPoint a b j ⋏ scalarAt B x ≐ b*b ⋏
  scalarAt z' x ≐ spectralPoint a' b' j' ⋏ scalarAt B' x ≐ b'*b'

ipra_subst pair [subst_scalarAt]

private theorem replace (w u l r p A D : PTm n) (hw : Γ ⊢[PRAAx] w ≐ u)
    (hl : Γ ⊢[PRAAx] l ≐ r) : Γ ⊢[PRAAx]
    GaussianEulerPowerIncrement.point p (shifted w l) l A D ≐
      GaussianEulerPowerIncrement.point p (shifted u r) r A D := by
  ipra_rw [hw,hl]

theorem row (i k x L m a b j a' b' j' : PTm n)
    (clock : Γ ⊢[PRAAx] budget g k x L m) (hi : Γ ⊢[PRAAx] lt i (count g k x))
    (hb : Γ ⊢[PRAAx] le one b) (hb' : Γ ⊢[PRAAx] le one b')
    (lo : Γ ⊢[PRAAx] le b a) (fine : Γ ⊢[PRAAx] le (resolution L m) b')
    (near : Γ ⊢[PRAAx] distanceBounded (point a b j (b*one)) (point a' b' j' (b'*one)) two b')
    (data : Γ ⊢[PRAAx] pair z B z' B' x a b j a' b' j') :
    Γ ⊢[PRAAx] distanceBounded (inst2 (nodeBody g g.logClock z B) i x)
      (inst2 (nodeBody g g.logClock z' B') i x) (rowCost L) ((nodeDen g x+i)*unit m) := by
  let A := nodeNum g i x
  let D := nodeDen g x
  let X := integerCutoff g i x
  let T := succ (unit k)
  have hD : Γ ⊢[PRAAx] le one D := unit_positive _
  have hA := le_trans hD (show Γ ⊢[PRAAx] le D A from le_add_right _ _)
  unfold budget at clock
  ipra_rcases clock as ⟨off,cut,hH,grid,hp,late⟩
  have index : Γ ⊢[PRAAx] lt i (panels g T x) := le_congr (.eqRefl _) (count_eq g k x).eqSymm hi
  have last := RHContourRowBound.before g i T x (Common.one_le_succ _) off index
  have hk : Γ ⊢[PRAAx] le X T :=
    Division.quo_lt_of_lt_mul (Common.pos_of_one_le hD) (le_congr (.eqRefl _) (mul_comm T D) last)
  have endpt := le_congr (.eqRefl _) (mul_comm _ _) (right_cutoff_bounds (Γ := Γ) A D hD).andE₂.andE₁
  have mass := RHContourInitialMass.bound g A D X x L hA hD (le_trans hk cut) endpt hH
  have shift := RHContourInitialShift.compare g _ i x _ L m _ _ _ _ _ b' grid hi
    (Common.one_le_mul _ _ hb hb) (Common.one_le_mul _ _ hb' hb') hp late hb' fine
    (left a b j hb lo) (change a b j a' b' j' b' hb hb' near)
  have den := Common.one_le_mul _ _ hA (unit_positive (Γ := Γ) m)
  have product := distance_mul_left hD den mass shift
  have eq : Γ ⊢[PRAAx] A ≐ D+i :=
    congrAdd (.eqRefl _) ((congrAdd off (.eqRefl _)).eqTrans (zero_add _))
  unfold pair at data
  ipra_rcases data as ⟨hz,hB,hz',hB'⟩
  rw [node_body_at,node_body_at]
  unfold nodePrime
  have e := replace _ _ _ _ (scalarAt g.logClock x) A D hz hB
  have e' := replace _ _ _ _ (scalarAt g.logClock x) A D hz' hB'
  exact distance_congr ((qmul_commutative _ _).eqTrans (qmul_congr e.eqSymm (.eqRefl _)))
    ((qmul_commutative _ _).eqTrans (qmul_congr e'.eqSymm (.eqRefl _))) (.eqRefl _) (congrMul eq (.eqRefl _))
    (distance_radius_mono _ _ _ _ (rowCost L) _ (Common.one_le_mul _ _ hD den) den
      (by unfold rowCost; ipra_le!) product)

theorem compare (k x L m a b j a' b' j' : PTm n)
    (clock : Γ ⊢[PRAAx] budget g k x L m)
    (hb : Γ ⊢[PRAAx] le one b) (hb' : Γ ⊢[PRAAx] le one b')
    (lo : Γ ⊢[PRAAx] le b a) (fine : Γ ⊢[PRAAx] le (resolution L m) b')
    (near : Γ ⊢[PRAAx] distanceBounded (point a b j (b*one)) (point a' b' j' (b'*one)) two b')
    (data : Γ ⊢[PRAAx] pair z B z' B' x a b j a' b' j') :
    let N := panels g (succ (unit k)) x
    Γ ⊢[PRAAx] distanceBounded (sum (nodeBody g g.logClock z B) N x)
      (sum (nodeBody g g.logClock z' B') N x) (succ k*rowCost L) (unit m) := by
  have e := (count_eq (Γ := Γ) g k x).eqSymm
  refine distance_congr (sum_index_congr _ e (.eqRefl _)) (sum_index_congr _ e (.eqRefl _))
    (.eqRefl _) (.eqRefl _) (dyadic _ _ k _ _ _ _ (unit_positive _) (unit_positive _) ?_)
  unfold rows
  ipra_enter [hi] with [clock,hb,hb',lo,fine,near,data] using [subst_nodeDen]
  exact row g z B z' B' (var 0) _ _ _ _ _ _ _ _ _ _ clock hi hb hb' lo fine near data

#print axioms row
#print axioms compare

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialPrime
