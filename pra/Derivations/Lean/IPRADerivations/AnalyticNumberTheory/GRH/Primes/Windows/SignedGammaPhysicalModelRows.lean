import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaLiteralBaseRows
import IPRADerivations.Core.BinderTactics

/-!
# Compute the signed series at the named physical samples

Pack the actual finite series evaluated at each independently spaced
named base. The precision used to choose the finite multiplier depends
on the grid input and the error denominator, so it can be fixed before
choosing the multiplier itself.
-/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaPhysicalModelRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)
open GaussianCoefficientNameBounds (unit)
open GaussianPolynomialForwardDifferenceGridError (rowBound)
open GaussianRootSchedule (binaryLength)
open PrimeRemainderHarmonicEntryReadback (mesh)
open PrimeRemainderNamedMeshClock (clock)
open RationalHarmonicInterval (horizon)
open SignedGammaGeometricAmplitudeBound (sourceBound weightDenominator)
open SignedGammaGeometricRowPayment
  (baseClock literalRows modelRows modelValue nodeCount rowGain row_bound_at_denominator)
open SignedGammaLiteralBaseRows (grid_base_rows meshRate physicalBody physicalData)
open SignedGammaSignedSampleJet (source_bound_from_sum)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_scalarAt {m : ℕ} (σ : Fin n → PTm m) (f : PTm 1) (x : PTm n) :
    Syn.subst σ (scalarAt f x) = scalarAt f (Syn.subst σ x) := by
  simp only [scalarAt,Syn.subst_subst]

private def modelSchema (grid : Grid) (H : PTm 1) (fpos fneg f : PTm 2) : PTm 3 :=
  modelValue grid H fpos fneg (var 1) (inst2 f (var 0) (var 2))

private def modelBody (grid : Grid) (H : PTm 1) (fpos fneg f : PTm 2) : PTm 2 :=
  Syn.subst (Matrix.vecCons (var 0) (pairVectorField 1 (var 1))) (modelSchema grid H fpos fneg f)

def modelBuffer (grid : Grid) (H : PTm 1) (fpos fneg f : PTm 2) (p y : PTm n) : PTm n :=
  sequence (modelBody grid H fpos fneg f) (nodeCount grid p) (pairT (fstT p) y)

private theorem model_body_at (grid : Grid) (H : PTm 1) (fpos fneg f : PTm 2) (x y i : PTm n) :
    Γ ⊢[PRAAx] inst2 (modelBody grid H fpos fneg f) i (pairT x y) ≐
      modelValue grid H fpos fneg x (inst2 f i y) := by
  have read := subst_pairVector_eq (Γ := Γ) (modelSchema grid H fpos fneg f) i ![x,y]
  change Γ ⊢[PRAAx] inst2 (modelBody grid H fpos fneg f) i (pairT x y) ≐
    Syn.subst ![i,x,y] (modelSchema grid H fpos fneg f) at read
  simpa [modelSchema] using read

theorem model_buffer_rows (grid : Grid) (H : PTm 1) (fpos fneg f : PTm 2) (p y : PTm n) :
    Γ ⊢[PRAAx] modelRows grid H fpos fneg f p y (modelBuffer grid H fpos fneg f p y) := by
  ipra_enter [index] using [modelRows,modelBuffer]
  exact (sequence_decode (modelBody grid H fpos fneg f) index).eqTrans
    (model_body_at grid H fpos fneg f (fstT (Syn.shift p)) (Syn.shift y) (var 0))

private theorem base_clock_congr (grid : Grid) (H : PTm 1) (p p' R U V E D : PTm n)
    (head : Γ ⊢[PRAAx] fstT p ≐ fstT p') :
    Γ ⊢[PRAAx] baseClock grid H p R U V E D ≐ baseClock grid H p' R U V E D := by
  let x := fstT p
  let x' := fstT p'
  have N : Γ ⊢[PRAAx] scalarAt H x ≐ scalarAt H x' := Prf.eqCongr H (fun _ => head)
  have a : Γ ⊢[PRAAx] scalarAt grid.scale x ≐ scalarAt grid.scale x' :=
    Prf.eqCongr grid.scale (fun _ => head)
  have K : Γ ⊢[PRAAx] scalarAt grid.order x ≐ scalarAt grid.order x' :=
    Prf.eqCongr grid.order (fun _ => head)
  have S : Γ ⊢[PRAAx] scalarAt grid.denominator x ≐ scalarAt grid.denominator x' :=
    Prf.eqCongr grid.denominator (fun _ => head)
  have scale := congrMul (congrMul (congrAp2 powF K a) (congrAp2 powF K S))
      (congrMul (.eqRefl (num 9)) (congrAp2 powF N (congrSucc S)))
  have power := congrAp2 powF N (.eqRefl R)
  have gain : Γ ⊢[PRAAx] rowGain grid H p R U V ≐ rowGain grid H p' R U V :=
    congrMul scale (congrMul N (congrMul (.eqRefl (U+V)) (congrMul N power)))
  unfold baseClock
  ipra_congr (binaryLength (var 0) : PTm 1) with [congrMul (congrMul gain (.eqRefl E)) (.eqRefl D)]

/-- Joining the actual finite base rows to their packed signed model
pays any requested row denominator at an explicit noncircular clock. -/
theorem row_against_physical_model (grid : Grid) (H : PTm 1) (fpos fneg : PTm 2)
    (x Q l L D : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (ha : Γ ⊢[PRAAx] le one (scalarAt grid.scale x))
    (hQ : Γ ⊢[PRAAx] le one Q)
    (hD : Γ ⊢[PRAAx] le one D)
    (hsmall : Γ ⊢[PRAAx] le (pw (scalarAt grid.scale x) (num 3)) Q) :
    let S := scalarAt grid.denominator x
    let a := scalarAt grid.scale x
    let N := succ (scalarAt grid.order x)
    let Hx := scalarAt H x
    let U := ap2 (sumF fpos) Hx x
    let V := ap2 (sumF fneg) Hx x
    let r := baseClock grid H (pairT x zero) (num 4) U V (num 3) D
    let p := pairT x (meshRate S a Q N l L r)
    let y := physicalData S a Q N r
    (Γ ⊢[PRAAx] le (horizon (succ S) S (mesh l)) L) →
    (Γ ⊢[PRAAx] le (clock S a Q N r) l) →
    (Γ ⊢[PRAAx] rowBound (literalRows grid H fpos fneg p)
      (modelBuffer grid H fpos fneg physicalBody p y) (nodeCount grid p) one D) := by
  intro S a N Hx U V r p y hL hl
  have head : Γ ⊢[PRAAx] x ≐ fstT p := (fst_pair x _).eqSymm
  have hp : Γ ⊢[PRAAx] sourceBound fpos (scalarAt H (fstT p)) (fstT p) U := by
    ipra_eqSubst (sourceBound fpos (scalarAt H (var 0)) (var 0) (Syn.shift U)) using
      head, (source_bound_from_sum fpos Hx x) [subst_scalarAt,Hx,U]
  have hn : Γ ⊢[PRAAx] sourceBound fneg (scalarAt H (fstT p)) (fstT p) V := by
    ipra_eqSubst (sourceBound fneg (scalarAt H (var 0)) (var 0) (Syn.shift V)) using
      head, (source_bound_from_sum fneg Hx x) [subst_scalarAt,Hx,V]
  have equalClock : Γ ⊢[PRAAx] baseClock grid H p (num 4) U V (num 3) D ≐ r :=
    base_clock_congr grid H p (pairT x zero) (num 4) U V (num 3) D
      (head.eqSymm.eqTrans (fst_pair x zero).eqSymm)
  have paid := le_congr equalClock.eqSymm (.eqRefl r) (le_refl r)
  have hR : Γ ⊢[PRAAx] le one (num 4) := le_of_eq_add (d := num 3) (by ipra_ring)
  exact row_bound_at_denominator grid H fpos fneg physicalBody p y
    (modelBuffer grid H fpos fneg physicalBody p y) (num 4) (num 3) r U V D
    hR hD hp hn (grid_base_rows grid x Q l L r hS ha hQ hsmall hL hl)
    (model_buffer_rows grid H fpos fneg physicalBody p y) paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaPhysicalModelRows
