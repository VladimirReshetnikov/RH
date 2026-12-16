import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLiftAlignment
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramCorrection

/-! # Align two matrix lifts over the same Gram projection

The correction is integral. Its product with J is integral as soon
as J is integral. The fiber calculation also works for rational J. -/

set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 9900

namespace LeanProofs.IPRA.Analysis.RationalMetricPairing

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalCosetCode (Family congruent subst_congruent witness subst_witness)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalIntegralAdjugate (weight subst_weight)
open RationalIntegralBlocks (integerRect subst_integerRect integer_mul)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {G X Y U V b p Q : PTm n}
open RationalColumnList (pack subst_pack)
namespace GramFamily

variable {F : GramFamily} {N x y i : PTm n}
variable {A B J t : PTm n}

def realizes (F : GramFamily) (N x y A J t : PTm n) :=
  let p := inst1 F.width x
  matEq (matMul (F.projection x) A p (inst1 F.ambient x) t)
    (matMul (F.target N x y) J p N t) p t

def move (F : GramFamily) (N x y A J t : PTm n) :=
  shiftLift A (F.correction N x y) J (inst1 F.ambient x) N t

ipra_subst realizes [subst_inst1,subst_matEq,subst_matMul,subst_projection,subst_target]
ipra_subst move [subst_inst1,subst_shiftLift,subst_correction]

theorem align (h : Γ ⊢[PRAAx] F.recovered N x y)
    (a : Γ ⊢[PRAAx] F.realizes N x x A J t) :
    Γ ⊢[PRAAx] F.realizes N x y (F.move N x y A J t) J t :=
  shift_eq a h.andE₂

theorem common_fiber (h : Γ ⊢[PRAAx] F.recovered N x y)
    (a : Γ ⊢[PRAAx] F.realizes N x x A J t) (b : Γ ⊢[PRAAx] F.realizes N x y B J t)
    (ij : Γ ⊢[PRAAx] integerRect J N t) :
    let p := inst1 F.width x
    let d := inst1 F.ambient x
    let P := F.projection x
    Γ ⊢[PRAAx] integerRect (matMul (F.correction N x y) J d N t) d t ⋏
      matEq (matMul P (F.move N x y A J t) p d t) (matMul P B p d t) p t :=
  .andI (integer_mul h.andE₁ ij) (matEq_trans (align h a) (matEq_symm b))

#print axioms common_fiber

end GramFamily
end LeanProofs.IPRA.Analysis.RationalMetricPairing
