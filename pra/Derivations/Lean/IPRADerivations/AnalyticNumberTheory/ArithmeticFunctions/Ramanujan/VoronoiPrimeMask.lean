import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiPrimeRows

/-! # The support of the Jacobi test

Only indices that are units at the level and at which the translated
Jacobi residue vanishes contribute to the signed sum. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open ModularArithmetic (jacobiBit subst_jacobiBit)
open SignedUnitPermutation (unitPart unit_part_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def primeMask (q h M j t u : PTm n) :=
  jacobiBit q h M (rem (t*u) M) j * eqb (gcd u M) one
ipra_subst primeMask [subst_jacobiBit,rem,subst_ap2,subst_eqb,↓Gcd.subst_gcd]

theorem mask_bit (q h M j t u : PTm n) :
    Γ ⊢[PRAAx] (primeMask q h M j t u ≐ zero) ⋎ (primeMask q h M j t u ≐ one) := by
  have both (a b : PTm n) (ha : Γ ⊢[PRAAx] (a ≐ zero) ⋎ (a ≐ one))
      (hb : Γ ⊢[PRAAx] (b ≐ zero) ⋎ (b ≐ one)) :
      Γ ⊢[PRAAx] (a*b ≐ zero) ⋎ (a*b ≐ one) := by
    ipra_cases hb as [off,on] with [ha]
    · exact .orI₁ ((congrMul (.eqRefl _) off).eqTrans (mul_zero _))
    · have eq := (congrMul (.eqRefl a) on).eqTrans (Common.mul_one_right a)
      exact .orE ha (.orI₁ (eq.wk.eqTrans .hyp0)) (.orI₂ (eq.wk.eqTrans .hyp0))
  exact both _ _ (Common.eqb_zero_or_one _ _) (Common.eqb_zero_or_one _ _)

def primeTerms (x : ZB) := ZB.dotBody primeRows (unitPart x)
def termData (q h M j t v : PTm n) := pairT (primeData q h M j t) (pairT M v)
ipra_subst termData [subst_primeData,subst_pairT]

theorem prime_term (x : ZB) (q h M j t v u : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((primeTerms x).val u (termData q h M j t v))
      (ZT.ofNat (primeMask q h M j t u) * x.val u v) := by
  unfold primeTerms termData primeMask
  have d := ZB.dot_at (Γ := Γ) primeRows (unitPart x) (primeData q h M j t) (pairT M v) u
  have a := prime_at (Γ := Γ) q h M j t u
  have b := unit_part_at (Γ := Γ) x M v u
  ipra_zlc d + ZT.toZ Γ ((unitPart x).val u (pairT M v)) * a +
    𝔞 (jacobiBit q h M (rem (t*u) M) j) * b

#print axioms subst_primeMask
#print axioms mask_bit
#print axioms subst_termData
#print axioms prime_term

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
