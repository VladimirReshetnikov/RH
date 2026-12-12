import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeField

/-! The three local multiplication matrices now need only integral
monic relations. They can act on a noncyclic common lattice. Keep
the frame, volume quotient, and both signed index losses unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 380000
set_option maxRecDepth 8300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack.Frames

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open Primes (prime)
open RationalMonicExactEmbeddingCap (polynomial)
open RationalMonicScalarNorm (multiplicationMatrix)
open RationalPolynomialGaussianEmbedding (coefficients)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalCrossScalar (ready shaped rows)
open TerminalIndexEffective (request)
open TerminalIndexOrbit (residue_shape)
open TerminalIndexSplit (changed gainFactor raw)
open TerminalLatticeSpan (scaled fieldBasis fieldRelations firstMap secondMap thirdMap)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalStandardBasis (localAt)
open TerminalTraceGram (Data)
open TerminalWeightedPair (atInput)

variable {n : ℕ} {Γ : List (Fm PTm n)} (f : Frames) (a : Data 1)
  (s : SourceData) (P τ h r : PTm 1)

def reducedGram (p x : PTm n) :=
  let c := f.changes a
  let F := atInput (a.field r) x
  (changed F (inst2 (c.leftTable a r) p x) (inst2 (c.rightTable a r) p x)).D

def spanBasis (p x C E e b : PTm n) :=
  let F := atInput (a.field r) x
  let m := scalarAt a.degree x
  fieldBasis p F.F (f.reducedGram a r p x) (residue F.modulus m C e) (residue F.modulus m E b)
    (gainFactor s r p x) m

def cofactorIdentity (p F m A k d C e W w j t : PTm n) :=
  le j t ⋏ length W ≐ succ w ⋏
  TerminalIndexStack.equation (polynomial (rows F m) m) (raw A k d)
    (coefficients C (succ e)) W (RationalPrimeValuation.ratio p j zero)

def spanTests (p x H u C E W Z e b w z i j J K L : PTm n) :=
  let c := f.changes a
  let m := scalarAt a.degree x
  let F := atInput (a.field r) x
  let k := scalarAt r x
  let d := inst2 (Changes.degree a) p x
  let t := request s one τ h p x
  length H ≐ succ u ⋏ gammaModulo F (inst2 c.scalarLeft p x) (inst2 c.scalarRight p x) d H ⋏
  cofactorIdentity p F.modulus m (inst2 c.selectedLeft p x) k d C e W w i t ⋏
  cofactorIdentity p F.modulus m (inst2 c.selectedRight p x) k d E b Z z j t ⋏
  fieldRelations p F.F (f.reducedGram a r p x) (residue F.modulus m C e) (residue F.modulus m E b)
    (gainFactor s r p x) m J K L

theorem local_of_span (g v : PTm 2) (p x H u C E W Z e b w z i j J K L Y y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hr : Γ ⊢[PRAAx] le (scalarAt r x) (scalarAt a.columns x))
    (hc : Γ ⊢[PRAAx] f.original a r x)
    (hy : Γ ⊢[PRAAx] length Y ≐ succ y) (hv : Γ ⊢[PRAAx] f.equation a r p x Y)
    (ht : Γ ⊢[PRAAx] f.spanTests a s τ h r p x H u C E W Z e b w z i j J K L) :
    Γ ⊢[PRAAx] localAt s P τ h r ((a.field r).auxiliary r) (ZB.ofNat g) (ZB.ofNat v)
      ((a.field r).A r) a.degree p x (f.spanBasis a s r p x C E e b) := by
  let F := atInput (a.field r) x
  let m := scalarAt a.degree x
  let c := f.changes a
  let D := changed F (inst2 (c.leftTable a r) p x) (inst2 (c.rightTable a r) p x)
  let X := scaled F.F (f.reducedGram a r p x) (gainFactor s r p x) m
  let U := residue F.modulus m C e
  let V := residue F.modulus m E b
  let R := multiplicationMatrix F.F U m
  let S := multiplicationMatrix F.F V m
  unfold spanTests at ht
  ipra_rcases ht as ⟨len,eq,l,r',test⟩
  have d := ready F.modulus m D.pairing D.columnCount (D.entryDegree+D.entryDegree) hm
  have t := TerminalLatticeSpan.field p F.F (f.reducedGram a r p x) U V (gainFactor s r p x)
    m J K L hp hm (shaped _ _) d.andE₂.andE₂ (residue_shape _ _ _ _ hm) (residue_shape _ _ _ _ hm) test
  exact f.local_from_frame a s P τ h r g v p x H u (f.spanBasis a s r p x C E e b)
    (firstMap p X R S m J) (secondMap p X R S m K) (thirdMap p X R S m L)
    C E W Z e b w z i j hp hm hr hc (f.ratio_of_equation a r p x Y y hm hy hv)
    (.andI len (.andI eq (.andI t.andE₁ (.andI t.andE₂.andE₁
      (.andI (.andI l.andE₁ (.andI l.andE₂.andE₁ (.andI l.andE₂.andE₂ t.andE₂.andE₂.andE₁)))
        (.andI r'.andE₁ (.andI r'.andE₂.andE₁ (.andI r'.andE₂.andE₂ t.andE₂.andE₂.andE₂))))))))

#print axioms local_of_span

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack.Frames
