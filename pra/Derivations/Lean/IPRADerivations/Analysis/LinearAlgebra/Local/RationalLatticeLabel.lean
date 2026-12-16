import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCosetBasis


/-! # Labels for columns modulo any full rank integral lattice

A label fits below the absolute determinant. A collision supplies
integral coordinates witnessing membership of the difference in the
lattice, with no choice of representatives supplied by the caller. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 9600

namespace LeanProofs.IPRA.Analysis.RationalCosetCode

open_ipra
open RationalIntegralBlocks (integerRect subst_integerRect integer_mul integer_identity integer_add integer_neg)
open RationalMatrixAlgebra
open RationalBlockTriangular (matAdd subst_matAdd matAdd_congr_matEq matAdd_assoc matAdd_comm)
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_congr_matEq matMul_sub_right)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalIntegralAdjugate (weight subst_weight adj subst_adj)
open RationalSingleRestriction (basis subst_basis)
open RationalCyclicLift (gen coeff tail subst_gen subst_coeff subst_tail)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B X Y S T W M p q k U V D r z : PTm n}
variable {a b u v : PTm n}
open RationalIntegralAdjugate (integral)

def code (A p X : PTm n) := label (adj A p) p p (weight A p) X
def witness (A p X Y : PTm n) :=
  matMul (coordinates A p) (delta (adj A p) p p (weight A p) X Y) p p one

def congruent (A p X Y : PTm n) :=
  integerRect (witness A p X Y) p one ⋏
    matEq (matSub X Y p one) (matMul A (witness A p X Y) p p one) p one

ipra_subst code [subst_label,subst_adj,subst_weight]
ipra_subst witness [subst_matMul,subst_coordinates,subst_delta,subst_adj,subst_weight]
ipra_subst congruent [subst_integerRect,subst_witness,subst_matEq,subst_matSub,subst_matMul]

theorem code_lt (ia : Γ ⊢[PRAAx] integerMatrix A p)
    (nz : Γ ⊢[PRAAx] nonzero (determinant A p)) (ix : Γ ⊢[PRAAx] integerRect X p one) :
    Γ ⊢[PRAAx] lt (code A p X) (weight A p) :=
  lt_congr (.eqRefl _) (weight_kernel ia nz) (label_lt (M := weight A p) (integral ia nz) nz ix)

theorem collision (ia : Γ ⊢[PRAAx] integerMatrix A p)
    (nz : Γ ⊢[PRAAx] nonzero (determinant A p)) (ix : Γ ⊢[PRAAx] integerRect X p one)
    (iy : Γ ⊢[PRAAx] integerRect Y p one) (e : Γ ⊢[PRAAx] code A p X ≐ code A p Y) :
    Γ ⊢[PRAAx] congruent A p X Y := by
  have h := difference (M := weight A p) (integral ia nz) nz ix iy e
  have f := factors ia nz
  exact .andI (integer_mul f.andE₁ h.andE₁) (matEq_trans h.andE₂
    (matEq_trans (matMul_congr_left _ p p one (matEq_symm f.andE₂))
      (matMul_assoc _ _ _ _ _ _ _)))

#print axioms code_lt
#print axioms collision

end LeanProofs.IPRA.Analysis.RationalCosetCode
