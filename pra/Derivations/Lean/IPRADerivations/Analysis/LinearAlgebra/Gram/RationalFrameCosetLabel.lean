import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameCosetRank

/-! # A common position determines the matrix residue in one coset -/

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

open RationalIntegralBlocks (integerRect integer_mul)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalBlockTriangular (matAdd_comm matAdd_congr_matEq)
open RationalMatrixTraceAndProjectors (matAdd_sub_cancel matSub)
open RationalLatticeBox (rectKey rectKey_same rectKey_quotient rectQuotient)
open RationalPositiveDefiniteInverse (ratInv)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {X R Z M q t W G ctx : PTm n} {decoder : PTm 2}

open RationalLocalQuotient (difference_of_sum)
open RationalPositiveDefiniteInverse (ratInv_mul_left)
open RationalResidualBlock (integer_of_matEq)
variable {L D B Y H : PTm n}

open RationalLatticeBox (rectKey_congr rectKey_mul_left rectKey_lt subst_rectKey)
open RationalIntegralBlocks (integer_identity)
variable {A : PTm n}

open LeanProofs.IPRA.Foundations.FilteredEnumeration (included rank eq_of_rank_transport)
open RationalDeterminantPrimeIntegral (subst_integerMatrix)
open RationalPositiveDefiniteInverse (subst_ratInv)
open RationalScalarDeterminantGaussianEmbedding (subst_determinant)
open RationalPrimeValuation (subst_nonzero)

namespace CosetTable

variable {k m : PTm n}

variable {P : CosetTable}

def covers (P : CosetTable) (X M q ctx : PTm n) :=
  rectKey (inst2 P.matrix (rectKey X q q M) ctx) q q M ≐ rectKey X q q M

def labelled (P : CosetTable) (X M q ctx m : PTm n) :=
  P.covers X M q ctx ⋏ P.position X M q ctx ≐ m

ipra_subst covers [subst_rectKey]
ipra_subst labelled [subst_covers,subst_position]

theorem retained (hm : Γ ⊢[PRAAx] le one M)
    (x : Γ ⊢[PRAAx] basisLift W G X q) (table : Γ ⊢[PRAAx] P.integral M q ctx)
    (unit : Γ ⊢[PRAAx] P.accepts (identityMat q) M q ctx)
    (read : Γ ⊢[PRAAx] P.covers X M q ctx) :
    Γ ⊢[PRAAx] neg (inst2 P.keep (rectKey X q q M) (arg X M q ctx) ≐ zero) := by
  have ir := integral_at table (rectKey_lt X q q hm)
  have eq := relative_identity hm x ir read
  ipra_rw [keep_at P _ X M q ctx,eq] using [subst_inst2]
  exact unit

theorem key_eq (hm : Γ ⊢[PRAAx] le one M)
    (x : Γ ⊢[PRAAx] basisLift W G X q) (y : Γ ⊢[PRAAx] basisLift W H Y q)
    (table : Γ ⊢[PRAAx] P.integral M q ctx)
    (unit : Γ ⊢[PRAAx] P.accepts (identityMat q) M q ctx)
    (l : Γ ⊢[PRAAx] P.labelled X M q ctx m) (r : Γ ⊢[PRAAx] P.labelled Y M q ctx m)
    {J T h : PTm n} (iso : Γ ⊢[PRAAx] residueEquiv G H J T X Y B A Z M q t h)
    (f : Γ ⊢[PRAAx] P.stable B M q ctx) (g : Γ ⊢[PRAAx] P.stable A M q ctx) :
    Γ ⊢[PRAAx] rectKey X q q M ≐ rectKey Y q q M := by
  have b := iso.andE₁
  have a := iso.andE₂.andE₂.andE₁
  have xy := inclusion hm x y table a.andE₁ a.andE₂.andE₂.andE₂ g
  have yx := inclusion hm y x table b.andE₁ b.andE₂.andE₂.andE₂ f
  exact eq_of_rank_transport xy yx
    (rectKey_lt X q q hm) (retained hm x table unit l.andE₁)
    (rectKey_lt Y q q hm) (retained hm y table unit r.andE₁)
    (l.andE₂.eqTrans r.andE₂.eqSymm)

#print axioms key_eq

end CosetTable


end LeanProofs.IPRA.Analysis.RationalSplitColumn
