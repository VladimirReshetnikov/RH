import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameLabelCongruence

/-! # Recover a common reduction from individual lifts at an output residue -/

set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameLattices

open_ipra
open RationalSplitColumn
open FrameChoice (Representative)
open LeanProofs.IPRA.Foundations.BoundedSyntax (onRows)

variable {q : ℕ} {Γ : List (Fm PTm q)} {C : FrameLattices} {K : PTm 2}
variable {N i x b n j f g u m : PTm q}
variable {T : Chart q} {U : Representative (q+1)}

open RationalIntegralBlocks (integerRect)
open RationalDeterminantPrimeIntegral (integerMatrix)

namespace ListProgram

variable {P : ListProgram}

open RationalIntegralBlocks (subst_integerRect)
open RationalDeterminantPrimeIntegral (subst_integerMatrix)
open CosetTable (subst_basisLift)

variable {k W A B R : PTm q}

/-- A lift at a specified residue. The output and reference determine the
residue, while the choice of source form may vary from term to term. -/
def liftAt (P : ListProgram) (C : FrameLattices) (i x W A R : PTm q) :=
  let z := inst1 P.chart.address x
  let M := inst1 C.motion.level z
  let t := inst1 P.width x
  let d := C.frameSize t z
  let X := inst2 P.representative.matrix i x
  le one M ⋏ integerRect (inst1 P.chart.columns x) d t ⋏
    basisLift W A X d ⋏ rectKey X d d M ≐ R

ipra_subst liftAt [frameSize,subst_integerRect,subst_basisLift,subst_rectKey]
ipra_subst typed [frameSize,subst_integerMatrix,subst_integerRect,subst_rectKey]

theorem common_of_lifts (l : Γ ⊢[PRAAx] P.liftAt C i x W A R)
    (r : Γ ⊢[PRAAx] P.liftAt C k x W B R) :
    Γ ⊢[PRAAx] P.commonReduction C i k x W A B :=
  .andI l.andE₁ (.andI l.andE₂.andE₁ (.andI l.andE₂.andE₂.andE₁
    (.andI r.andE₂.andE₂.andE₁ (l.andE₂.andE₂.andE₂.eqTrans r.andE₂.andE₂.andE₂.eqSymm))))

#print axioms common_of_lifts

end ListProgram

end LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameLattices
