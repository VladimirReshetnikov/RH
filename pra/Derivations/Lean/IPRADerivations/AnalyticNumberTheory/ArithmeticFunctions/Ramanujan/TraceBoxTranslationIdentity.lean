import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicScalarFrame
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxTranslationIndex

/-! # The identity index in the translation list

The two cleared scalar identities are admissible at each prime power.
Their rank gives an explicit index in the list even when a clearing
factor vanishes modulo the full modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ)
open LeanProofs.IPRA.Analysis.CyclotomicFrame
  (scalarLeft scalarRight scalar_tests frameArgs diagonalArgs)
open ModularArithmetic.PrimePowerCRT (part_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def translationIdentity (T P U V a L H K : PTm n) :=
  translationIndex scalarLeft scalarRight T P U V a L H K (pairT L H)

ipra_subst translationIdentity [subst_translationIndex,subst_pairT]

theorem scalar_factors (T P U V a L H K : PTm n) (hp : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] unitaryFactors scalarLeft scalarRight T P U V a L H K (pairT L H) := by
  unfold unitaryFactors frameFactors
  ipra_enter [_hlt,hr,_hd] with [hp] using
    [translatedFrame,frameArgs,diagonalArgs,subst_pairT,liftZ,ZT.subst_mul,ZT.subst_ofNat]
  exact scalar_tests _ _ _ _ _ _ _ _ _ _ hp (part_positive _ _ hr)

theorem translation_identity (T P U V a L H K : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] le one K) :
    let r := translationIdentity T P U V a L H K
    Γ ⊢[PRAAx] lt r (translationCount T P U V a L H K) ⋏
      translationRep T P U V a L H K r ≐ localWords scalarLeft scalarRight T P U V a K (pairT L H) :=
  translation_rank scalarLeft scalarRight T P U V a L H K (pairT L H) hp hk
    (scalar_factors T P U V a L H K hp)

theorem translation_count_bounds (T P U V a L H K : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] le one (translationCount T P U V a L H K) ⋏
      le (translationCount T P U V a L H K) (wordLimit P K U*wordLimit P K V) :=
  .andI (le_trans (Common.one_le_succ _) (translation_identity T P U V a L H K hp hk).andE₁)
    (translation_count_le T P U V a L H K)

theorem translation_count_bounds_closed :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 8
      (let P := succ (var 1)
       let K := succ (var 7)
       let N := translationCount (var 0) P (var 2) (var 3) (var 4) (var 5) (var 6) K
       le one N ⋏ le N (wordLimit P K (var 2)*wordLimit P K (var 3))) :=
  closeUniv 8 (translation_count_bounds _ _ _ _ _ _ _ _ (Common.one_le_succ _) (Common.one_le_succ _))

#print axioms subst_translationIdentity
#print axioms scalar_factors
#print axioms translation_identity
#print axioms translation_count_bounds
#print axioms translation_count_bounds_closed

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
