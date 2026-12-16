import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramResidueLift

/-! # Lists of lifts modulo a computed Gram matrix -/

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

structure GramFamily where
  form : PTm 1
  columns : PTm 1
  ambient : PTm 1
  width : PTm 1
  points : PTm 2

namespace GramFamily

variable {F : GramFamily} {x y N i : PTm n}

def family (F : GramFamily) : Family where
  matrix := pairing F.form F.columns F.columns F.ambient F.width
  width := F.width
  points := F.points

def sameInput (F : GramFamily) (x y : PTm n) :=
  inst1 F.form x ≐ inst1 F.form y ⋏ inst1 F.columns x ≐ inst1 F.columns y ⋏
    inst1 F.ambient x ≐ inst1 F.ambient y ⋏ inst1 F.width x ≐ inst1 F.width y

def checks (F : GramFamily) (N x Q : PTm n) :=
  let b := inst1 F.ambient x
  let p := inst1 F.width x
  let G := inst1 F.form x
  let X := inst1 F.columns x
  let A := pairing G X X b p
  integerRect X b p ⋏ integerMatrix A p ⋏ nonzero (determinant A p) ⋏
    le (weight A p) Q ⋏ F.family.columns N x

ipra_subst sameInput [subst_inst1]
ipra_subst checks [subst_inst1,subst_pairing,subst_integerRect,subst_integerMatrix,subst_nonzero,
  subst_determinant,subst_weight,Family.subst_columns]

theorem matrix_at (F : GramFamily) (x : PTm n) :
    inst1 F.family.matrix x = pairing (inst1 F.form x) (inst1 F.columns x) (inst1 F.columns x)
      (inst1 F.ambient x) (inst1 F.width x) := by
  simp only [family,inst1,subst_pairing]

theorem regular (h : Γ ⊢[PRAAx] F.checks N x Q) :
    Γ ⊢[PRAAx] F.family.regular N x Q := by
  unfold Family.regular
  rw [matrix_at]
  exact h.andE₂

theorem aligned (h : Γ ⊢[PRAAx] F.sameInput x y) :
    Γ ⊢[PRAAx] F.family.aligned x y := by
  unfold sameInput at h
  ipra_rcases h as ⟨g,c,a,w⟩
  refine .andI ?_ w
  rw [matrix_at,matrix_at]
  ipra_rw [g,c,a,w] using [subst_pairing]

#print axioms regular
#print axioms aligned

end GramFamily
end LeanProofs.IPRA.Analysis.RationalMetricPairing
