import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInitialPrime
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInitialRound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinPayment

/-! Compare the initial prime transform with the transform at the
rounded spectral point. Neither the spectral resolution nor the
required log precision depends on the denominator of the input. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialTransfer

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalFiniteSum (sum)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen)
open PrimeRemainderMellinDirichletPrefix (panels)
open PrimeRemainderMellinPrimeTranspose (nodeBody)
open RHContourInitialChart (a b j exact_vertex)
open RHContourInitialPower (resolution)
open RHContourInitialPrime (budget count rowCost)
open RHContourInitialRound (column row rounded_vertex)
open RHContourMellinGrid (bits)
open RHContourMellinPayment (cost paid horizon)
open RHContourMellinTaylor (radius)
open RetainedHorizontalContourGeometry (point)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def digits (k L m : PTm n) := binaryLength (succ k*rowCost L)+m
def mesh (k L m : PTm n) := resolution L (digits k L m)
def extra (k L m : PTm n) := cost one L (digits k L m)

ipra_subst digits
ipra_subst mesh
ipra_subst extra

private theorem shift_clock (L m p : PTm n) (h : Γ ⊢[PRAAx] le (cost one L m) p) :
    Γ ⊢[PRAAx] le (two*(unit L+one)*unit m) (unit p) := by
  have lo : Γ ⊢[PRAAx] le (two*(unit L+one)) (unit (two+L)) := by
    have e : Γ ⊢[PRAAx] unit (two+L) ≐ num 4*unit L :=
      (pw_add two two L).eqTrans (congrMul (pw_numeral 2 2) (.eqRefl _))
    exact le_congr (.eqRefl _) e.eqSymm (by ipra_le! with [unit_positive L])
  exact le_trans (le_congr (.eqRefl _) (pw_add two _ _).eqSymm (mul_le_mul_right (unit m) lo))
    (unit_monotone (by ipra_le! with [h] using [cost,radius]))

variable (g : Grid)

def source (k x L m : PTm n) : Fm PTm n :=
  let C := scalarAt g.source.cutoff x
  let M := scalarAt g.source.mesh x
  let p := scalarAt g.logClock x
  scalarAt g.offset x ≐ zero ⋏ le (succ (unit k)) C ⋏ le C (unit L) ⋏
  M ≐ GammaEulerConstantName.mesh p ⋏ le (M*pw two (two*(two*C))) (scalarAt g.source.horizon x) ⋏
  le (scalarAt g.gridClock x+extra k L m) p

ipra_subst source [subst_scalarAt,GammaEulerConstantName.mesh]

theorem funded (k x L m : PTm n) (h : Γ ⊢[PRAAx] source g k x L m) :
    Γ ⊢[PRAAx] budget g k x L (digits k L m) := by
  unfold source at h
  ipra_rcases h as ⟨off,cut,top,meshEq,hH,clock⟩
  let N := count g k x
  let C := scalarAt g.source.cutoff x
  let p := scalarAt g.logClock x
  let v := scalarAt g.gridClock x
  have hC := le_trans (Common.one_le_succ _) cut
  have hm := le_congr (.eqRefl _) meshEq.eqSymm
    (Common.one_le_mul _ _ (by ipra_pos) (unit_positive _))
  have edge : Γ ⊢[PRAAx] le (nodeNum g N x) (C*nodeDen g x) := by
    unfold nodeNum N count
    ipra_rw [off]
    ipra_le! with [mul_le_mul_right (nodeDen g x) cut]
  have later := le_trans (le_add_right _ _) clock
  have log := le_trans (le_add_left _ _) clock
  have precision := shift_clock L (digits k L m) p log
  have room : Γ ⊢[PRAAx] le (extra k L m) (bits g x) :=
    by ipra_le! with [clock,eq_add_of_le later] using [bits]
  have high := le_trans (horizon _ _ _ _ edge later)
    (le_congr (congrMul meshEq (.eqRefl _)) (.eqRefl _) hH)
  exact .andI off (.andI cut (.andI (.andI hC (.andI hm (.andI hH top)))
    (.andI (.andI (le_trans edge (mul_le_mul_right _ top))
      (.andI high (.andI (paid _ _ _ _ room) (le_refl _))))
      (.andI (le_trans (le_add_left _ _) log) precision))))

variable (z B z' B' : PTm 1)

theorem compare (k x L m a b j a' b' j' : PTm n)
    (h : Γ ⊢[PRAAx] source g k x L m)
    (hb : Γ ⊢[PRAAx] le one b) (hb' : Γ ⊢[PRAAx] le one b')
    (lo : Γ ⊢[PRAAx] le b a) (fine : Γ ⊢[PRAAx] le (mesh k L m) b')
    (near : Γ ⊢[PRAAx] distanceBounded (point a b j (b*one)) (point a' b' j' (b'*one)) two b')
    (data : Γ ⊢[PRAAx] RHContourInitialPrime.pair z B z' B' x a b j a' b' j') :
    let N := panels g (succ (unit k)) x
    Γ ⊢[PRAAx] distanceBounded (sum (nodeBody g g.logClock z B) N x)
      (sum (nodeBody g g.logClock z' B') N x) one (unit m) := by
  have cost := mul_le_mul_right (unit m) (binary_length_correct (Γ := Γ) (succ k*rowCost L)).andE₁
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive _) (unit_positive m)
    (le_congr (.eqRefl _) ((pw_add two _ _).eqSymm.eqTrans (one_mul _).eqSymm) cost)
    (RHContourInitialPrime.compare g z B z' B' k x L _ a b j a' b' j'
      (funded g k x L m h) hb hb' lo fine near data)

theorem rounded (k x L m W E D v R : PTm n)
    (h : Γ ⊢[PRAAx] source g k x L m)
    (hW : Γ ⊢[PRAAx] le two W) (hE : Γ ⊢[PRAAx] le one E)
    (hD : Γ ⊢[PRAAx] le one D) (room : Γ ⊢[PRAAx] le (num 128) (E*D))
    (hv : Γ ⊢[PRAAx] bounded v (num 64) one)
    (hR : Γ ⊢[PRAAx] le one R) (fine : Γ ⊢[PRAAx] le (mesh k L m) R)
    (data : Γ ⊢[PRAAx] RHContourInitialPrime.pair z B z' B' x (a W E D v) (b W E D v) (j W E D v)
      (column W E D v R) R (row W E D v R)) :
    let N := panels g (succ (unit k)) x
    Γ ⊢[PRAAx] distanceBounded (sum (nodeBody g g.logClock z B) N x)
      (sum (nodeBody g g.logClock z' B') N x) one (unit m) := by
  ipra_rcases exact_vertex W E D v hW hE hD room hv as ⟨eq,hb,lower,_⟩
  ipra_rcases rounded_vertex W E D v R hW hE hD room hv hR as ⟨_,_,_,near⟩
  exact compare g z B z' B' k x L m _ _ _ _ _ _ h hb hR
    (le_trans (by ipra_le!) lower) fine (distance_congr eq (.eqRefl _) (.eqRefl _) (.eqRefl _) near) data

#print axioms funded
#print axioms compare
#print axioms rounded

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialTransfer
