import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRectRestore
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameCosetMatch

/-! # Compute the integral representatives needed for a coset table -/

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

open RationalLatticeBox (readRect readRect_integer rectKey_readRect subst_readRect)
variable {S : PTm 2}

def parameters (M q ctx : PTm n) := pairT M (pairT q ctx)

def canonical (S : PTm 2) : CosetTable :=
  ⟨readRect (fstT (var 1)) (fstT (sndT (var 1))) (fstT (sndT (var 1))) (var 0), S⟩

ipra_subst parameters

theorem canonical_at (S : PTm 2) (k M q ctx : PTm n) :
    Γ ⊢[PRAAx] inst2 (canonical S).matrix k (parameters M q ctx) ≐ readRect M q q k := by
  simp only [parameters,canonical,inst2,subst_readRect,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw* [fst_pair,snd_pair] using [subst_readRect]

theorem canonical_integral (S : PTm 2) (M q ctx : PTm n) :
    Γ ⊢[PRAAx] (canonical S).integral M q (parameters M q ctx) := by
  unfold integral
  ipra_enter [_hk] using [subst_parameters,subst_inst2,subst_integerMatrix]
  ipra_rw [canonical_at S _ _ _ _] using [subst_integerMatrix]
  exact readRect_integer _ _ _ _

theorem canonical_covers (S : PTm 2) (X q ctx : PTm n) (hm : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] (canonical S).covers X M q (parameters M q ctx) := by
  unfold covers
  ipra_rw [canonical_at S _ _ _ _] using [subst_rectKey]
  exact rectKey_readRect X q q hm

theorem canonical_ready
    (unit : Γ ⊢[PRAAx] (canonical S).accepts (identityMat q) M q (parameters M q ctx))
    (c : Γ ⊢[PRAAx] (canonical S).closed M q (parameters M q ctx)) :
    Γ ⊢[PRAAx] (canonical S).ready M q (parameters M q ctx) :=
  .andI (canonical_integral S M q ctx) (.andI unit c)

#print axioms canonical_covers
#print axioms canonical_ready

end CosetTable


end LeanProofs.IPRA.Analysis.RationalSplitColumn
