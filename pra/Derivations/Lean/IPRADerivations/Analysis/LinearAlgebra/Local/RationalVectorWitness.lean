import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFieldIndexReduction
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.PrimePartProduct

/-! # Storing the short vector at a large prime

For an integral multiplication matrix L and a coprime factorization
of its absolute determinant, the short vector has norm t times a
bounded factor s. When t is the q-part and q exceeds that bound,
s is a coprime factor of the short vector's own norm. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimePartSum (part subst_part part_split coprime_part_of_lt)
open LeanProofs.IPRA.DiophantineNumberTheory.CoprimeFactor (good good_of_split)
open LeanProofs.IPRA.Foundations.IntegerRoot (root)
open RationalBlockAlgebraDeterminant (isRatField)
open RationalIntegralAdjugate (weight subst_weight)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra (matEq matMul)
open RationalShortMultiple (vector coefficient)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (inRegAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e m L q C : PTm n}

def primeIndex (q L m : PTm n) := part q (weight L m)

ipra_subst primeIndex [subst_part,subst_weight]

theorem prime_vector_witness (field : Γ ⊢[PRAAx] isRatField E e m)
    (base : Γ ⊢[PRAAx] integerBasis E m) (reg : Γ ⊢[PRAAx] inRegAlg E e m L)
    (il : Γ ⊢[PRAAx] integerRect L m m) (hm : Γ ⊢[PRAAx] le one m)
    (hq : Γ ⊢[PRAAx] prime q) (live : Γ ⊢[PRAAx] le one (weight L m))
    (large : Γ ⊢[PRAAx] lt C q)
    (cap : Γ ⊢[PRAAx] box E m C (root (primeIndex q L m) m)) :
    let t := primeIndex q L m
    let u := quo (weight L m) t
    let W := vector L m t
    let Z := coefficient L m t
    let s := quo (norm E m W) t
    Γ ⊢[PRAAx] integerRect W m one ⋏ integerRect Z m one ⋏
      matEq (matMul L Z m m one) (scaleMat (natCode u) W m one) m one ⋏
      le s C ⋏ norm E m W ≐ t*s ⋏ norm E m Z ≐ s*pw u (pred m) ⋏
      gcd q u ≐ one ⋏ good s (norm E m W) := by
  intro t u W Z s
  have factors := part_split hq live
  ipra_rcases factors as ⟨ht,hu,det,cop,unit⟩
  have sol := vector_witness field base reg il hm ht hu det cop cap
  ipra_rcases sol as ⟨iw,iz,rel,hs,small,w,z⟩
  have ok := good_of_split hs ht (w.eqTrans (mul_comm t s))
    (coprime_part_of_lt (weight L m) hq hs (lt_of_le_of_lt small large))
  exact ipra_and [iw,iz,rel,small,w,z,unit,ok]

#print axioms subst_primeIndex
#print axioms prime_vector_witness

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
