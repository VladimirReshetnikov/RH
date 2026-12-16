import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSplitActionCentre

/-! # Compute scalar actions on the three summands of a split frame -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockTriangular (matAdd subst_matAdd zeroMat subst_zeroMat)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}


open RationalBlockRank (KernelFamily)
open RationalCosetCode (Family)
open RationalMetricPairing (GramFamily)

variable {C : Motion} {W : GramFamily} {P : Padding} {F : KernelFamily} {Z : Closing} {I : Family}
variable {T N x y a c p d : PTm n}

namespace OrbitMap

variable {K : PTm n}

def restrictAction (K P J q d h : PTm n) :=
  matMul P (extend K J q q d h) d q (d*h)

def headScalar (K p b h : PTm n) :=
  restrictAction K (headOut p b) (headIn p b) (p+(b+p)) p h

def bodyScalar (K p b h : PTm n) :=
  restrictAction K (midOut p b) (bodyIn p b) (p+(b+p)) b h

def footScalar (K p b h : PTm n) :=
  restrictAction K (footOut p b) (footIn p b) (p+(b+p)) p h

def normalBlocks (K : PTm n) (C : Motion) (W : GramFamily) (P : Padding) (F : KernelFamily)
    (N x a c : PTm n) :=
  let h := inst1 F.degree x
  let p := N*h
  let b := inst1 C.dimension x
  let H := headScalar K p b h
  let A := bodyScalar K p b h
  let B := footScalar K p b h
  let valid := fun E => correctionAction H A B (inst1 C.metric x) (inst1 C.halfForm x) E p b h
  projectedAction K H A B p b h ⋏ valid (C.correction W N x a) ⋏ valid (P.second C F N x c)

def fullBlocks (K : PTm n) (Z : Closing) (C : Motion) (W : GramFamily) (P : Padding)
    (F : KernelFamily) (I : Family) (N x y a c : PTm n) :=
  let h := inst1 F.degree x
  let p := N*h
  let b := inst1 C.dimension x
  normalBlocks K C W P F N x a c ⋏
    respectsRect (headScalar K p b h) (footScalar K p b h) (Z.correction C P F I N x y) p p h

def compatible (U : OrbitMap n) (K : PTm n) (C : Motion) (F : KernelFamily) (N x : PTm n) :=
  let h := inst1 F.degree x
  let p := N*h
  respects K K U.matrix (p+(inst1 C.dimension x+p)) h

theorem normal_compatible (ok : Γ ⊢[PRAAx] normalBlocks K C W P F N x a c) :
    Γ ⊢[PRAAx] (normal C W P F N x a c).compatible K C F N x :=
  respects_mul (respects_eichler (inst1 C.level x) ok.andE₁ ok.andE₂.andE₂)
    (respects_eichler (inst1 C.level x) ok.andE₁ ok.andE₂.andE₁)

theorem full_compatible (ok : Γ ⊢[PRAAx] fullBlocks K Z C W P F I N x y a c) :
    Γ ⊢[PRAAx] (full Z C W P F I N x y a c).compatible K C F N x :=
  respects_mul (respects_centre (inst1 C.level x) ok.andE₁.andE₁ ok.andE₂)
    (normal_compatible ok.andE₁)

#print axioms normal_compatible
#print axioms full_compatible

end OrbitMap

end LeanProofs.IPRA.Analysis.RationalSplitColumn
