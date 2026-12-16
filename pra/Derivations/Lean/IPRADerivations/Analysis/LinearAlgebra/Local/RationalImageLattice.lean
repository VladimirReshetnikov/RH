import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSelectedProjection

/-! # Index of divisibility in a rational column image

For integral X and any rational matrix P, construct integral S and Y
with P X S = M P Y. The nonzero determinant of S has absolute value at
most M to the rank of P. Any factorization gives a usable rank bound. -/

set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 8700

namespace LeanProofs.IPRA.Analysis.RationalImageLattice

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open PairedDiscriminants (magnitude)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralBlocks (integerRect integer_mul)
open RationalIntegralProjection (rank selected sectionOf image_lift rank_le subst_rank subst_sectionOf)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {P X M b m p r : PTm n}

def rows (P X b m p : PTm n) :=
  matMul (RationalIntegralProjection.map P b m) X (rank P b m) m p
def basis (P X b m p M : PTm n) :=
  RationalLevelBasis.basis (rows P X b m p) p (rank P b m) M
def preimage (P X b m p M : PTm n) :=
  matMul (sectionOf P b m) (RationalLevelBasis.quotient (rows P X b m p) p (rank P b m) M)
    m (rank P b m) p

ipra_subst rows [subst_matMul,RationalIntegralProjection.subst_map,subst_rank]
ipra_subst basis [RationalLevelBasis.subst_basis,subst_rows,subst_rank]
ipra_subst preimage [subst_matMul,subst_sectionOf,RationalLevelBasis.subst_quotient,subst_rows,subst_rank]

def solution (P X S Y b m p M r : PTm n) :=
  integerMatrix S p ⋏ nonzero (determinant S p) ⋏ le (magnitude (determinant S p)) (pw M r) ⋏
  integerRect Y m p ⋏ matEq (matMul P (matMul X S m p p) b m p)
    (scaleMat (natCode M) (matMul P Y b m p) b p) b p

theorem solve (ix : Γ ⊢[PRAAx] integerRect X m p) (hm : Γ ⊢[PRAAx] le one M)
    (hr : Γ ⊢[PRAAx] le (rank P b m) r) :
    Γ ⊢[PRAAx] solution P X (basis P X b m p M) (preimage P X b m p M) b m p M r := by
  have proj := selected (Γ := Γ) P b m
  have cost := RationalLevelBasis.index (integer_mul proj.andE₁ ix) hm hr
  exact .andI cost.andE₁ (.andI cost.andE₂.andE₁
    (.andI cost.andE₂.andE₂ (image_lift proj ix hm)))

theorem from_factor {A B : PTm n} (ix : Γ ⊢[PRAAx] integerRect X m p)
    (hm : Γ ⊢[PRAAx] le one M)
    (eq : Γ ⊢[PRAAx] matEq (matMul A B b r m) P b m) :
    Γ ⊢[PRAAx] solution P X (basis P X b m p M) (preimage P X b m p M) b m p M r :=
  solve ix hm (rank_le eq)

#print axioms solve
#print axioms from_factor

end LeanProofs.IPRA.Analysis.RationalImageLattice
