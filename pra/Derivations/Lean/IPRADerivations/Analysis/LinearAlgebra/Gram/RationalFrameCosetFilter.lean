import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameRelativeResidue
import IPRADerivations.Foundations.FilteredRankTransport

/-! # Rank a matrix residue in a coset by relative membership -/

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

structure CosetTable where
  matrix : PTm 2
  member : PTm 2

namespace CosetTable

variable {k m : PTm n}

variable {P : CosetTable}

def accepts (P : CosetTable) (A M q ctx : PTm n) :=
  neg (inst2 P.member (rectKey A q q M) ctx ≐ zero)

def arg (X M q ctx : PTm n) := pairT X (pairT M (pairT q ctx))

def keep (P : CosetTable) : PTm 2 :=
  let X := fstT (var 1)
  let M := fstT (sndT (var 1))
  let q := fstT (sndT (sndT (var 1)))
  let ctx := sndT (sndT (sndT (var 1)))
  inst2 P.member (rectKey (transition X (inst2 P.matrix (var 0) ctx) q) q q M) ctx

def position (P : CosetTable) (X M q ctx : PTm n) :=
  rank P.keep (rectKey X q q M) (arg X M q ctx)

def integral (P : CosetTable) (M q ctx : PTm n) :=
  Fm.all (lt (var 0) (pw (pw (Syn.shift M) (Syn.shift q)) (Syn.shift q)) ⟶
    integerMatrix (inst2 P.matrix (var 0) (Syn.shift ctx)) (Syn.shift q))

def stable (P : CosetTable) (B M q ctx : PTm n) :=
  Fm.all (integerMatrix (var 0) (Syn.shift q) ⟶
    P.accepts (var 0) (Syn.shift M) (Syn.shift q) (Syn.shift ctx) ⟶
    P.accepts (matMul (Syn.shift B) (var 0) (Syn.shift q) (Syn.shift q) (Syn.shift q))
      (Syn.shift M) (Syn.shift q) (Syn.shift ctx))

ipra_subst accepts [subst_rectKey]
ipra_subst arg
ipra_subst position [rank,subst_rectKey,subst_arg]
ipra_subst integral [Syn.subst_shift,Syn.shift_subst,subst_integerMatrix]
ipra_subst stable [Syn.subst_shift,Syn.shift_subst,subst_integerMatrix,subst_accepts,subst_matMul]
ipra_subst basisLift [subst_nonzero,subst_determinant,subst_integerMatrix,subst_ratInv,
  subst_matEq,subst_metricGram]

theorem keep_at (P : CosetTable) (k X M q ctx : PTm n) :
    Γ ⊢[PRAAx] inst2 P.keep k (arg X M q ctx) ≐
      inst2 P.member (rectKey (transition X (inst2 P.matrix k ctx) q) q q M) ctx := by
  ipra_eval [keep,subst_rectKey,subst_transition,subst_inst2]
  let u := pairT X (pairT M (pairT q ctx))
  change Γ ⊢[PRAAx] inst2 P.member (rectKey (transition (fstT u)
    (inst2 P.matrix k (sndT (sndT (sndT u)))) (fstT (sndT (sndT u))))
    (fstT (sndT (sndT u))) (fstT (sndT (sndT u))) (fstT (sndT u))) (sndT (sndT (sndT u))) ≐ _
  unfold u
  ipra_rw [fst_pair _ _,snd_pair _ _,fst_pair _ _,snd_pair _ _,fst_pair _ _,snd_pair _ _]
    using [subst_inst2,subst_transition,subst_rectKey]

theorem stable_at (h : Γ ⊢[PRAAx] P.stable B M q ctx)
    (ia : Γ ⊢[PRAAx] integerMatrix A q) (ok : Γ ⊢[PRAAx] P.accepts A M q ctx) :
    Γ ⊢[PRAAx] P.accepts (matMul B A q q q) M q ctx := by
  ipra_elim h at A with [ia,ok] using [stable,subst_integerMatrix,subst_accepts,subst_matMul]

#print axioms keep_at
#print axioms stable_at

end CosetTable


end LeanProofs.IPRA.Analysis.RationalSplitColumn
