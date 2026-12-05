import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaGeometricPowerSeries
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootAdequacySchedule
import IPRADerivations.Core.BinderTactics

/-! Uniform error payment for the original signed samples at a finite mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaGeometricRowPayment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianPolynomialForwardDifferenceGridError (rowBound)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRootSchedule (binaryLength)
open SignedGammaGeometricAmplitudeBound (sourceBound weightDenominator)
open SignedGammaGeometricPowerSeries (nodeBase nodeScale powerSeries signed_node_distance)
open SignedGammaGeometricWeights (geometricGrid)
open SignedGammaLiteralMomentReadback (amplitudeBody)
open SignedGammaSignedSampleJet (signedSamples)
open SignedGammaWindowSelection (Grid)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_scalarAt {m : ℕ} (σ : Fin n → PTm m) (f : PTm 1) (x : PTm n) :
    Syn.subst σ (Grid.scalarAt f x) = Grid.scalarAt f (Syn.subst σ x) := by
  simp only [Grid.scalarAt, Syn.subst_subst]

def nodeCount (grid : Grid) (p : PTm n) : PTm n :=
  succ (Grid.scalarAt grid.order (fstT p))

def literalRows (grid : Grid) (horizon : PTm 1) (fpos fneg : PTm 2) (p : PTm n) : PTm n :=
  let x := fstT p
  let g := geometricGrid grid horizon
  signedSamples (amplitudeBody g fpos) (amplitudeBody g fneg) p
    (Grid.scalarAt horizon x) (Grid.scalarAt grid.order x)

def modelValue (grid : Grid) (horizon : PTm 1) (fpos fneg : PTm 2) (x w : PTm n) : PTm n :=
  let N := Grid.scalarAt horizon x
  qmul (nodeScale grid horizon x) (qsub (powerSeries fpos N x w) (powerSeries fneg N x w))

/-- Each approximation may have its own base, with one common radius
and error bound across the mesh. -/
def baseRows (grid : Grid) (f : PTm 2) (p y R E Q : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (nodeCount grid p)) ⟶
    let z := nodeBase grid (Syn.shift p) (var 0)
    let w := inst2 f (var 0) (Syn.shift y)
    bounded z (Syn.shift R) one ⋏ bounded w (Syn.shift R) one ⋏
      distanceBounded z w (Syn.shift E) (Syn.shift Q))

/-- A target row realizes the signed series with the original
coefficients and normalization at its approximating bases. -/
def modelRows (grid : Grid) (horizon : PTm 1) (fpos fneg f : PTm 2) (p y W : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (nodeCount grid p)) ⟶
    entry (Syn.shift W) (var 0) ≐
      modelValue grid horizon fpos fneg (fstT (Syn.shift p)) (inst2 f (var 0) (Syn.shift y)))

/-- The finite series and literal normalization multiply the error
numerator by this common factor at every node. -/
def rowGain (grid : Grid) (horizon : PTm 1) (p R Upos Uneg : PTm n) : PTm n :=
  let x := fstT p
  let N := Grid.scalarAt horizon x
  let K := Grid.scalarAt grid.order x
  let S := Grid.scalarAt grid.denominator x
  let C := pw (Grid.scalarAt grid.scale x) K*pw S K*weightDenominator S N
  C*(N*((Upos+Uneg)*(N*pw R N)))

ipra_subst nodeCount [subst_scalarAt]

private theorem shift_nodeCount (grid : Grid) (p : PTm n) :
    Syn.shift (nodeCount grid p) = nodeCount grid (Syn.shift p) :=
  subst_nodeCount (fun i => var i.succ) grid p

ipra_subst literalRows [subst_scalarAt, signedSamples, GaussianRationalMatrixFiniteSums.minusOne,
  GaussianRationalReciprocal.qone]
ipra_subst modelValue [subst_scalarAt, powerSeries, GaussianRationalFiniteSum.sum]
ipra_subst baseRows [Syn.subst_shift, Syn.shift_subst, shift_nodeCount]
ipra_subst modelRows [Syn.subst_shift, Syn.shift_subst, shift_nodeCount]
ipra_subst rowGain [subst_scalarAt]

private theorem base_at (grid : Grid) (f : PTm 2) (p y R E Q j : PTm n)
    (h : Γ ⊢[PRAAx] baseRows grid f p y R E Q) (hj : Γ ⊢[PRAAx] lt j (nodeCount grid p)) :
    Γ ⊢[PRAAx] bounded (nodeBase grid p j) R one ⋏ bounded (inst2 f j y) R one ⋏
      distanceBounded (nodeBase grid p j) (inst2 f j y) E Q := by
  ipra_elim h at j with [hj] using [baseRows]

private theorem model_at (grid : Grid) (horizon : PTm 1) (fpos fneg f : PTm 2) (p y W j : PTm n)
    (h : Γ ⊢[PRAAx] modelRows grid horizon fpos fneg f p y W)
    (hj : Γ ⊢[PRAAx] lt j (nodeCount grid p)) :
    Γ ⊢[PRAAx] entry W j ≐ modelValue grid horizon fpos fneg (fstT p) (inst2 f j y) := by
  ipra_elim h at j with [hj] using [modelRows]

/-- Lift the uniform base estimates to all entries of the literal
signed row and pay any supplied error conversion. -/
theorem row_bound_of_base_rows (grid : Grid) (horizon : PTm 1) (fpos fneg f : PTm 2)
    (p y W R E Q Upos Uneg A D : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hQ : Γ ⊢[PRAAx] le one Q) (hD : Γ ⊢[PRAAx] le one D)
    (hpos : Γ ⊢[PRAAx] sourceBound fpos (Grid.scalarAt horizon (fstT p)) (fstT p) Upos)
    (hneg : Γ ⊢[PRAAx] sourceBound fneg (Grid.scalarAt horizon (fstT p)) (fstT p) Uneg)
    (hbase : Γ ⊢[PRAAx] baseRows grid f p y R E Q)
    (hmodel : Γ ⊢[PRAAx] modelRows grid horizon fpos fneg f p y W)
    (hpay : Γ ⊢[PRAAx] le ((rowGain grid horizon p R Upos Uneg*E)*D) (A*Q)) :
    Γ ⊢[PRAAx] rowBound (literalRows grid horizon fpos fneg p) W (nodeCount grid p) A D := by
  ipra_enter [hj] with [hR, hQ, hD, hpos, hneg, hbase, hmodel, hpay] using [subst_scalarAt]
  let j : PTm (n+1) := var 0
  let P := Syn.shift p
  let Y := Syn.shift y
  let R' := Syn.shift R
  let E' := Syn.shift E
  let Q' := Syn.shift Q
  let U' := Syn.shift Upos
  let V' := Syn.shift Uneg
  let w := inst2 f j Y
  let K := Grid.scalarAt grid.order (fstT P)
  let Δ := lt j (succ K) :: Γ.map Fm.shift
  have atBases := base_at grid f P Y R' E' Q' j hbase hj
  have atModel := model_at grid horizon fpos fneg f P Y (Syn.shift W) j hmodel hj
  have point := signed_node_distance grid horizon fpos fneg P j w R' E' Q' U' V'
    hj hR hQ atBases.andE₁ atBases.andE₂.andE₁ atBases.andE₂.andE₂ hpos hneg
  let x := fstT P
  let N := Grid.scalarAt horizon x
  let S := Grid.scalarAt grid.denominator x
  let C := pw (Grid.scalarAt grid.scale x) K*pw S K*weightDenominator S N
  have factor : Δ ⊢[PRAAx] C*(N*((U'+V')*(N*pw R' N*E'))) ≐
      rowGain grid horizon P R' U' V'*E' := by
    unfold rowGain C K N x
    ipra_ring
  have raw := distance_congr (.eqRefl (entry (literalRows grid horizon fpos fneg P) j))
    atModel.eqSymm factor (.eqRefl Q') point
  exact distance_radius_mono _ _ _ _ _ _ hQ hD hpay raw

/-- A base approximation at this dyadic precision pays an arbitrary
positive denominator prescribed for the signed-row error. -/
def baseClock (grid : Grid) (horizon : PTm 1) (p R Upos Uneg E D : PTm n) : PTm n :=
  binaryLength ((rowGain grid horizon p R Upos Uneg*E)*D)

theorem row_bound_at_denominator (grid : Grid) (horizon : PTm 1) (fpos fneg f : PTm 2)
    (p y W R E t Upos Uneg D : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hD : Γ ⊢[PRAAx] le one D)
    (hpos : Γ ⊢[PRAAx] sourceBound fpos (Grid.scalarAt horizon (fstT p)) (fstT p) Upos)
    (hneg : Γ ⊢[PRAAx] sourceBound fneg (Grid.scalarAt horizon (fstT p)) (fstT p) Uneg)
    (hbase : Γ ⊢[PRAAx] baseRows grid f p y R E (unit t))
    (hmodel : Γ ⊢[PRAAx] modelRows grid horizon fpos fneg f p y W)
    (ht : Γ ⊢[PRAAx] le (baseClock grid horizon p R Upos Uneg E D) t) :
    Γ ⊢[PRAAx] rowBound (literalRows grid horizon fpos fneg p) W (nodeCount grid p) one D := by
  let C := (rowGain grid horizon p R Upos Uneg*E)*D
  have pay : Γ ⊢[PRAAx] le C (one*unit t) :=
    le_congr (.eqRefl C) (one_mul _).eqSymm
      (le_trans (GaussianRootSchedule.binary_length_correct C).andE₁ (unit_monotone ht))
  exact row_bound_of_base_rows grid horizon fpos fneg f p y W R E (unit t) Upos Uneg one D
    hR (unit_positive t) hD hpos hneg hbase hmodel pay

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaGeometricRowPayment
