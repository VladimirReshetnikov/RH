import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramResidueFamily

/-! # Integral representatives for every matching lift row -/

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

namespace GramFamily

variable {F : GramFamily} {x y N i : PTm n}

def difference (F : GramFamily) (i x y : PTm n) :=
  let X := inst1 F.columns x
  lifts (inst1 F.form x) X X (inst1 F.ambient x) (inst1 F.width x)
    (inst2 F.points i x) (inst2 F.points i y)

def differences (F : GramFamily) (N x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ F.difference (var 0) (Syn.shift x) (Syn.shift y))

ipra_subst difference [subst_lifts,subst_inst1]
ipra_subst differences [subst_difference,Syn.shift_subst,Syn.subst_shift]

theorem at_index (h : Γ ⊢[PRAAx] F.checks N x Q)
    (eq : Γ ⊢[PRAAx] F.family.equivalent N x y) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] F.difference i x y := by
  have c := Family.at_column eq hi
  rw [matrix_at] at c
  exact lift_residue h.andE₁ c

theorem differences_of_labels (h : Γ ⊢[PRAAx] F.checks N x Q)
    (eq : Γ ⊢[PRAAx] F.family.equivalent N x y) :
    Γ ⊢[PRAAx] F.differences N x y := by
  unfold differences
  ipra_enter [hi] with [h,eq] using [subst_checks,Family.subst_equivalent,subst_difference]
  exact at_index h eq hi

#print axioms differences_of_labels

end GramFamily
end LeanProofs.IPRA.Analysis.RationalMetricPairing
