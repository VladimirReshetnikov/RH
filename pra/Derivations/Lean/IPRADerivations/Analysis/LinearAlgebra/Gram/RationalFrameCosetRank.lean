import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameCosetFilter

/-! # Transfer every retained entry by multiplication in the reduced stabilizer -/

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

theorem integral_at (h : Γ ⊢[PRAAx] P.integral M q ctx)
    (hk : Γ ⊢[PRAAx] lt k (pw (pw M q) q)) :
    Γ ⊢[PRAAx] integerMatrix (inst2 P.matrix k ctx) q := by
  ipra_elim h at k with [hk] using [integral,subst_integerMatrix,subst_inst2]

theorem transfer (hm : Γ ⊢[PRAAx] le one M)
    (x : Γ ⊢[PRAAx] basisLift W G X q) (y : Γ ⊢[PRAAx] basisLift W H Y q)
    (ir : Γ ⊢[PRAAx] integerMatrix (inst2 P.matrix k ctx) q)
    (ib : Γ ⊢[PRAAx] integerMatrix B q)
    (e : Γ ⊢[PRAAx] rectKey X q q M ≐ rectKey (matMul Y B q q q) q q M)
    (s : Γ ⊢[PRAAx] P.stable B M q ctx)
    (ok : Γ ⊢[PRAAx] neg (inst2 P.keep k (arg X M q ctx) ≐ zero)) :
    Γ ⊢[PRAAx] neg (inst2 P.keep k (arg Y M q ctx) ≐ zero) := by
  ipra_rw [keep_at P k X M q ctx] at ok
  have next := stable_at s (integer_mul x.andE₂.andE₂.andE₁ ir) ok
  have eq := relative_transport hm x y ir ib e
  ipra_rw [keep_at P k Y M q ctx,eq] using [subst_inst2]
  exact next

theorem inclusion (hm : Γ ⊢[PRAAx] le one M)
    (x : Γ ⊢[PRAAx] basisLift W G X q) (y : Γ ⊢[PRAAx] basisLift W H Y q)
    (table : Γ ⊢[PRAAx] P.integral M q ctx)
    (ib : Γ ⊢[PRAAx] integerMatrix B q)
    (e : Γ ⊢[PRAAx] rectKey X q q M ≐ rectKey (matMul Y B q q q) q q M)
    (s : Γ ⊢[PRAAx] P.stable B M q ctx) :
    Γ ⊢[PRAAx] included P.keep P.keep (arg X M q ctx) (arg Y M q ctx) (pw (pw M q) q) := by
  unfold included
  ipra_enter [hk,ok] with [hm,x,y,table,ib,e,s] using [subst_arg,subst_basisLift,subst_integral,
    subst_integerMatrix,subst_rectKey,subst_matMul,subst_stable,subst_inst2]
  exact transfer hm x y (integral_at table hk) ib e s ok

#print axioms inclusion

end CosetTable


end LeanProofs.IPRA.Analysis.RationalSplitColumn
