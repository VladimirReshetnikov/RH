import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameCosetLabel

/-! # Compare labels using only membership of the two reduced changes of basis -/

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

def closed (P : CosetTable) (M q ctx : PTm n) :=
  Fm.all (integerMatrix (var 0) (Syn.shift q) ⟶
    P.accepts (var 0) (Syn.shift M) (Syn.shift q) (Syn.shift ctx) ⟶
    P.stable (var 0) (Syn.shift M) (Syn.shift q) (Syn.shift ctx))

def ready (P : CosetTable) (M q ctx : PTm n) :=
  P.integral M q ctx ⋏ P.accepts (identityMat q) M q ctx ⋏ P.closed M q ctx

ipra_subst closed [Syn.subst_shift,Syn.shift_subst,subst_integerMatrix,subst_accepts,subst_stable]
ipra_subst ready [subst_integral,subst_accepts,subst_identityMat,subst_closed]

theorem stable_of_member (c : Γ ⊢[PRAAx] P.closed M q ctx)
    (ib : Γ ⊢[PRAAx] integerMatrix B q) (mem : Γ ⊢[PRAAx] P.accepts B M q ctx) :
    Γ ⊢[PRAAx] P.stable B M q ctx := by
  ipra_elim c at B with [ib,mem] using [closed,subst_integerMatrix,subst_accepts,subst_stable]

theorem match_labels (hm : Γ ⊢[PRAAx] le one M)
    (x : Γ ⊢[PRAAx] basisLift W G X q) (y : Γ ⊢[PRAAx] basisLift W H Y q)
    (table : Γ ⊢[PRAAx] P.ready M q ctx)
    (l : Γ ⊢[PRAAx] P.labelled X M q ctx m) (r : Γ ⊢[PRAAx] P.labelled Y M q ctx m)
    {J T h : PTm n} (iso : Γ ⊢[PRAAx] residueEquiv G H J T X Y B A Z M q t h)
    (f : Γ ⊢[PRAAx] P.accepts B M q ctx) (g : Γ ⊢[PRAAx] P.accepts A M q ctx) :
    Γ ⊢[PRAAx] rectKey X q q M ≐ rectKey Y q q M :=
  key_eq hm x y table.andE₁ table.andE₂.andE₁ l r iso
    (stable_of_member table.andE₂.andE₂ iso.andE₁.andE₁ f)
    (stable_of_member table.andE₂.andE₂ iso.andE₂.andE₂.andE₁.andE₁ g)

#print axioms match_labels

end CosetTable


end LeanProofs.IPRA.Analysis.RationalSplitColumn
