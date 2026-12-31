import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCompressedRegular
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSplitResidueImage
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalReducedRadical

/-! # A radical generator from a reduced algebra on a split image

Suppose ST = pI, and the image of S modulo p carries the regular
action of a smaller reduced algebra. If Z = TY and ZY are integral,
then SZ² = pZY vanishes modulo p. Compression detects the vanishing
of SZ, so Y is integral up to normalization. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 38000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalBlockRank (regular_comm)
open RationalMatrixAlgebra
open RationalSlicedFrame (compress_integral)
open RationalStarAlgebraTraceForm (inRegAlg subst_inRegAlg isCommRatAlg subst_isCommRatAlg inRegAlg_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p E a h F b k S T P J D Z : PTm n}

theorem compressed_reduction (hp : Γ ⊢[PRAAx] prime p)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E a h) (small : Γ ⊢[PRAAx] isCommRatAlg F b k)
    (rs : Γ ⊢[PRAAx] inRegAlg E a h S) (split : Γ ⊢[PRAAx] splitImage p S P J D h k)
    (f : Γ ⊢[PRAAx] liftsBasis E a F P J h k) (red : Γ ⊢[PRAAx] reducedAt p F k)
    (rz : Γ ⊢[PRAAx] inRegAlg E a h Z) (iz : Γ ⊢[PRAAx] integralRect p Z h h)
    (z2 : Γ ⊢[PRAAx] bound p (matMul S (matMul Z Z h h h) h h h) h h (ZT.ofNat one)) :
    Γ ⊢[PRAAx] bound p (matMul S Z h h h) h h (ZT.ofNat one) := by
  have c := regular_comm alg rz rs
  have iw := compress_integral hp split.andE₂.andE₁ split.andE₂.andE₂.andE₁ iz
  exact split_zero hp split iz c (reduced_regular hp red (compressed_regular alg small f rz)
    iw (split_square hp split iz c z2))

theorem compressed_radical (hp : Γ ⊢[PRAAx] prime p)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E a h) (small : Γ ⊢[PRAAx] isCommRatAlg F b k)
    (rs : Γ ⊢[PRAAx] inRegAlg E a h S) (rt : Γ ⊢[PRAAx] inRegAlg E a h T)
    (st : Γ ⊢[PRAAx] primeMultiple p S T h)
    (split : Γ ⊢[PRAAx] splitImage p S P J D h k) (f : Γ ⊢[PRAAx] liftsBasis E a F P J h k)
    (red : Γ ⊢[PRAAx] reducedAt p F k) : Γ ⊢[PRAAx] radicalAt p E a T h := by
  unfold radicalAt
  ipra_enter [ry,iz,izy] with [hp,alg,small,rs,rt,st,split,f,red] using [subst_prime,
    subst_isCommRatAlg,subst_inRegAlg,subst_primeMultiple,subst_splitImage,subst_liftsBasis,
    subst_reducedAt,subst_integralRect,subst_matMul,subst_bound]
  have rz := inRegAlg_mul alg.andE₁ rt ry
  refine prime_cancel hp st (compressed_reduction hp alg small rs split f red rz iz ?_)
  refine of_equal hp ?_ (prime_bound hp st izy)
  ipra_mat_mul [regular_comm alg rz rt]

#print axioms compressed_reduction
#print axioms compressed_radical

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
