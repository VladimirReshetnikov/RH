import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexFrameProgram
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexModulus
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexPlaces
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexLocalTests

/-! # Reuse the measurement at exceptional primes

One coordinate identity on the fixed input suffices for every prime.
The field input supplies integrality of the modulus. Read the target
basis and its inverse from the tests already used in the selection. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack.FramePlan

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRowIndependence (subst_transpose)
open Primes (prime)
open RationalMatrixAlgebra (matMul subst_matMul)
open RationalPolynomialMatrix (subst_selection)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open SpreadColumnBasis (Measurement)
open SpreadRamifiedIndex (Index PrimeData everyPrime readings fixed_modulus)
open TerminalIndexSplit (scalar)
open TerminalLatticeSample (fixed fieldInput cutoff)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalStandardBasis (simple)
open TerminalWeightedPair (atInput)

variable {n : ℕ} (f : FramePlan 1) (v : PlacePlan 2)
variable (a : TerminalTraceGram.Data 1) (cut r B m : PTm 1)

def atPoint (x : PTm n) : FramePlan n :=
  ⟨scalarAt f.baseLeft x, scalarAt f.baseRight x, scalarAt f.D x, scalarAt f.E x,
    scalarAt f.Y x, scalarAt f.Z x⟩

def fixedOriginal (x : PTm n) :=
  (f.atPoint x).original (atInput (fixed a cut r) x) (scalarAt B x) (scalarAt m x)
    (scalarAt r x) (Frames.width a x)

ipra_subst fixedOriginal [original,atPoint,coordsLeft,coordsRight,coordinates,family,twisted,
  TerminalIndexSplit.changed,atInput,TerminalCorrectedGram.Data.F,TerminalIndexResidues.subst_entries,
  subst_pad,subst_left,subst_right,Frames.width,TerminalCrossScalar.subst_rows,subst_scalarAt,
  subst_selection,subst_transpose]

def change (t : Measurement 2) (L : PTm 1) :=
  let x := Syn.shift (var 0 : PTm 1)
  (f.atPoint x).compile v (atInput (fixed a cut r) x) t (var 0) (Syn.shift B)
    (Syn.shift L) (Syn.shift m) (Syn.shift r) (Frames.width a x)

variable (s : SourceData) (P τ h k : PTm 1) (G V : PTm 2)

def exceptional (t : Measurement 2) :=
  let p := var 0
  let x := Syn.shift (var 0 : PTm 1)
  let b := fixed a cut r
  let M := cutoff s P τ h k r b G V
  Fm.all (lt p (Syn.shift M) ⟶ prime p ⟶
    neg (simple s P τ h r (b.auxiliary r) (ZB.ofNat G) (ZB.ofNat V) p x
      (scalarAt (b.A r) x) (scalarAt b.degree x)) ⟶
    (f.atPoint x).localChecks v (atInput b x) t p (scalar p (-s.rounded.val p x))
      (Syn.shift B) (Syn.shift m) (Syn.shift r) (Frames.width a x))

private theorem shifted (X : PTm 1) : scalarAt X (var 1 : PTm 2) = Syn.shift X :=
  TerminalWeightedWitness.read X

theorem readings_of_tests {Γ : List (Fm PTm 1)} {I : Index 1} {U : PTm 2} {t : PrimeData 2}
    {S q c Y X K j J z A R L N y Q Z u : PTm 1}
    (tests : Γ ⊢[PRAAx] everyPrime I U S q c Y X K j J z A R L m N y Q Z u t)
    (field : Γ ⊢[PRAAx] fieldInput a cut r) (hr : Γ ⊢[PRAAx] le r a.columns)
    (orig : Γ ⊢[PRAAx] f.fixedOriginal a cut r B m (var 0))
    (localData : Γ ⊢[PRAAx] f.exceptional v a cut r B m s P τ h k G V t.target) :
    Γ ⊢[PRAAx] readings s P τ h k G V (fixed a cut r) (matMul R B L m r) L r
      (f.change v a cut r B m t.target L) := by
  have hm : Γ ⊢[PRAAx] le one a.degree := field.andE₁
  have modulus := fixed_modulus a cut r field
  unfold readings needed
  ipra_enter [hi,hp,bad] with [hm,hr,orig] using [subst_fixedOriginal]
  ipra_scope p sh Δ
  let x := (var 1 : PTm 2)
  have target := (tests.allOpen.wk.wk.wk.impE hp).andE₂.andE₁
  have modp := modulus.allOpen.wk.wk.wk.impE hp
  have src := ((localData.allOpen.wk.wk.wk.impE hi).impE hp).impE bad
  have pos : Δ ⊢[PRAAx] le one (scalarAt a.degree x) := by
    rw [shifted a.degree]
    exact hm
  have fit := Frames.fits a (var 0) x pos
  have hw := Frames.fixed_width (Γ := Δ) a cut r (var 0) x
  rw [Frames.degree_at] at fit hw
  unfold fixedOriginal at orig
  rw [shifted B,shifted m,shifted r] at orig
  rw [shifted r]
  apply MixedData.clears_of_checks hp
  exact (f.atPoint x).checked v (atInput (fixed a cut r) x) hp
    (by
      change Δ ⊢[PRAAx] le (Syn.shift r) (scalarAt a.columns x)
      rw [shifted a.columns]
      exact hr) pos hw fit target modp orig src

#print axioms readings_of_tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack.FramePlan
