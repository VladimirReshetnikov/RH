import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIndexOrder

/-! # A principal relation for the unrounded output column

Let β have norm t·u, with u prime to t and to C!. Reduction
returns a companion Z of index h ≤ C, and a short integral W
of norm t·h with βZ = uW. The multiplier u is prime to the
entire index t·h. There is no size hypothesis on t. -/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.RationalBoundedInputs

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (factorial_quotient)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_mul_right)
open LeanProofs.IPRA.DiophantineNumberTheory.CoprimeFactor (good)
open RationalBlockAlgebraDeterminant (isRatField)
open RationalDeterminantFamily (boundedEntries)
open RationalIntegralBlocks (integerRect integerBasis)
open RationalIntegralRepresentation (norm goodClean box_of_entries)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra (matEq matMul)
open RationalShortMultiple (vector coefficient)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e m C d t β : PTm n}

def principalRelation (E m β t Z h W u : PTm n) : Fm PTm n :=
  integerRect W m one ⋏ norm E m W ≐ t*h ⋏ le one u ⋏ gcd u (t*h) ≐ one ⋏
    matEq (matMul (regRep E m β) Z m m one) (scaleMat (natCode u) W m one) m one

theorem output_relation (field : Γ ⊢[PRAAx] isRatField E e m)
    (base : Γ ⊢[PRAAx] integerBasis E m) (hm : Γ ⊢[PRAAx] le one m)
    (cap : Γ ⊢[PRAAx] boundedEntries E m m d) (small : Γ ⊢[PRAAx] le (pw (m*m*d) m) C)
    (ib : Γ ⊢[PRAAx] integerRect β m one) (g : Γ ⊢[PRAAx] goodClean E m β t C) :
    let L := regRep E m β
    let Z := coefficient L m t
    let h := reduced E m β t
    Γ ⊢[PRAAx] integerRect Z m one ⋏ good h (norm E m Z) ⋏ le h C ⋏
      principalRelation E m β t Z h (vector L m t) (quo (norm E m β) t) := by
  intro L Z h
  unfold goodClean good at g
  ipra_rcases g as ⟨⟨ht,hu,det,cop⟩,clean⟩
  have sol := RationalIntegralRepresentation.reduce field base ib hm ht hu det cop clean
    (box_of_entries _ field.andE₁ base cap small)
  ipra_rcases sol as ⟨iw,iz,rel,leC,w,_,ok⟩
  have div := dvd_of_multiple (factorial_quotient h C ok.andE₁ leC).eqSymm
  have primeTo := coprime_mul_right (Gcd.coprime_symm cop)
    (Gcd.coprime_divisors clean (dvd_refl _) div)
  exact ipra_and [iz,ok,leC,iw,w,hu,primeTo,rel]

#print axioms output_relation

end LeanProofs.IPRA.Analysis.RationalBoundedInputs
