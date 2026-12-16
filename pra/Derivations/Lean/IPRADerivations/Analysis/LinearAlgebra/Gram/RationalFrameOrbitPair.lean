import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameOrbitFinal

/-! # Compare the original frames under the two products -/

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

/-- The instance of frame-set separation used for this ordered pair.
Both transformations act directly on the original columns. -/
def collision (Z : Closing) (C : Motion) (W : GramFamily) (P : Padding) (F : KernelFamily)
    (I : Family) (N x y a c : PTm n) :=
  let p := N*inst1 F.degree x
  let d := inst1 C.dimension x
  fullAllowed Z C W P F I N x y a c ⋏ normalAllowed C W P F N y a c ⋏
    matEq (fullImage Z C W P F I N x y a c) (normalImage C W P F N y a c) (p+(d+p)) N

ipra_subst collision [subst_inst1,subst_fullAllowed,subst_normalAllowed,subst_matEq,
  subst_fullImage,subst_normalImage]

theorem collide {S : PTm n}
    (mx : Γ ⊢[PRAAx] C.moved W N x a)
    (rx : Γ ⊢[PRAAx] P.realigned C W F T (F.multipliers N x c) N x c a)
    (my : Γ ⊢[PRAAx] C.moved W N y a)
    (ry : Γ ⊢[PRAAx] P.realigned C W F S (F.multipliers N y c) N y c a)
    (deg : Γ ⊢[PRAAx] inst1 F.degree y ≐ inst1 F.degree x)
    (dim : Γ ⊢[PRAAx] inst1 C.dimension y ≐ inst1 C.dimension x)
    (meet : Γ ⊢[PRAAx] Z.meeting C W P F I N x y a c) :
    Γ ⊢[PRAAx] collision Z C W P F I N x y a c := by
  have l := close mx rx meet
  have r := normalize my ry
  have e := r.andE₂
  ipra_rw [deg,dim] at e using [subst_inst1,subst_matEq,subst_normalImage,subst_finish]
  exact .andI l.andE₁ (.andI r.andE₁ (matEq_trans l.andE₂ (matEq_symm e)))

#print axioms collide

end OrbitMap
end LeanProofs.IPRA.Analysis.RationalSplitColumn
