import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNormRelation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalVectorWitness

/-! # A bounded factor and a norm relation for a short vector

The same short vector supplies the column in the norm relation
and the pair to be stored. Its residual norm factor is at most C,
so a prime exceeding C is coprime to this factor. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.DiophantineNumberTheory.CoprimeFactor (good)
open RationalBlockAlgebraDeterminant (isRatField)
open RationalDeterminantFamily (boundedEntries)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalShortMultiple (coefficient vector)
open RationalStarAlgebraTraceForm (inRegAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q E e m C d L : PTm n}

theorem bounded_relation (field : Γ ⊢[PRAAx] isRatField E e m)
    (base : Γ ⊢[PRAAx] integerBasis E m) (hm : Γ ⊢[PRAAx] le one m)
    (cap : Γ ⊢[PRAAx] boundedEntries E m m d) (small : Γ ⊢[PRAAx] le (pw (m*m*d) m) C)
    (hq : Γ ⊢[PRAAx] prime q) (large : Γ ⊢[PRAAx] lt C q)
    (reg : Γ ⊢[PRAAx] inRegAlg E e m L) (il : Γ ⊢[PRAAx] integerRect L m m)
    (live : Γ ⊢[PRAAx] le one (weight L m)) :
    let t := primeIndex q L m
    let W := vector L m t
    let s := quo (norm E m W) t
    Γ ⊢[PRAAx] normRelation q E e m L (coefficient L m t) W t s (quo (weight L m) t) ⋏
      good s (norm E m W) ⋏ le s C := by
  intro t W s
  have sol := prime_vector_witness field base reg il hm hq live large
    (box_of_entries _ field.andE₁ base cap small)
  ipra_rcases sol as ⟨iw,iz,rel,leC,w,_,cu,ok⟩
  have cop := gcd_prime hq (Common.not_dvd_of_lt ok.andE₁ (lt_of_le_of_lt leC large))
  exact .andI (ipra_and [reg,iz,iw,w,cop,cu,rel]) (.andI ok leC)

#print axioms bounded_relation

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
