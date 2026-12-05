import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.PrincipalPrimeFactorTable
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.NonrealEulerRealFactorReadback

/-! Principal entries in the actual finite Euler mask, at zero ordinate
and both original sample clocks. The numerator and its dyadic denominator
are the same literal root weight used by the retained and square factors. -/

set_option autoImplicit false
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalEulerRealFactorReadback

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (qmul ofGaussian_canonical)
open GaussianRationalMetric (qsub)
open GaussianRationalReciprocal (qone)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianDominantPairAlgebra (radius_congr)
open GaussianReciprocalHorner (qmul_one_right)
open PrincipalTaylorCommonHead (unitSample)
open PrincipalRightUnitArithmetic (unitDirichletRow)
open ChangedLevelPrimeChain (edge level)
open ChangedLevelPrimeProduct (edgeFactor)
open PrincipalPrimeFactorTable (table at_prime row_zero prime_edge)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalHorner (qzero)
open ChangedLevelPrimeMask (mask)
open LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct (inst2_e)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP isP_01 prime_of_isP isP_of_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open NonrealEulerLocalFactors (factor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem row (q K p a b den d : PTm n) (hn : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] unitDirichletRow q K p d a b zero zero den ≐
      qmul (ComplexQuarticVariation.weight K a b d) (unitSample q d) := by
  let W := ComplexQuarticVariation.weight K a b d
  have phase : Γ ⊢[PRAAx] ComplexQuarticVariation.weightedPhase K p a b zero zero den d ≐ W :=
    (qmul_congr (.eqRefl _) (NonrealEulerRealFactorReadback.zero_ordinate p d den hn)).eqTrans
      (qmul_one_right W (ofGaussian_canonical _ _ (unit_positive K)))
  exact (qmul_congr (.eqRefl _) phase).eqTrans (qmul_commutative (unitSample q d) W)

theorem at_level (q K p a b den d : PTm n) (hn : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] qsub qone (unitDirichletRow q K p d a b zero zero den) ≐
      factor (rootWeight K a b d) (unit K) (unitSample q d) :=
  qsub_congr (.eqRefl _) (row q K p a b den d hn)

theorem dividing_entry (q m K p a b den d : PTm n) (hle : Γ ⊢[PRAAx] le d (q*m))
    (hp : Γ ⊢[PRAAx] prime d) (hd : Γ ⊢[PRAAx] dvd d q) :
    Γ ⊢[PRAAx] entry (table q m K p a b zero zero den) d ≐ qzero :=
  (at_prime q m K p a b zero zero den d hle).eqTrans (row_zero q K p a b zero zero den d hp hd)

theorem fresh_entry (q m K p a b den d : PTm n) (hn : Γ ⊢[PRAAx] le one den)
    (hle : Γ ⊢[PRAAx] le d (q*m)) (hp : Γ ⊢[PRAAx] prime d) (hf : Γ ⊢[PRAAx] neg (dvd d q)) :
    Γ ⊢[PRAAx] entry (table q m K p a b zero zero den) d ≐ ComplexQuarticVariation.weight K a b d := by
  have unitAt : Γ ⊢[PRAAx] unitSample q d ≐ qone := radius_congr (eqb_of_eq (gcd_prime hp hf)) (.eqRefl one)
  exact ((at_prime q m K p a b zero zero den d hle).eqTrans (row q K p a b den d hn)).eqTrans
    ((qmul_congr (.eqRefl _) unitAt).eqTrans (qmul_one_right _ (ofGaussian_canonical _ _ (unit_positive K))))

theorem fresh_edge (q m K p a b den i : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hm : Γ ⊢[PRAAx] le one m) (hn : Γ ⊢[PRAAx] le one den) (hp : Γ ⊢[PRAAx] prime (edge m i))
    (hf : Γ ⊢[PRAAx] neg (dvd (edge m i) (level q m i))) :
    let d := edge m i
    Γ ⊢[PRAAx] edgeFactor i q m (table q m K p a b zero zero den) ≐ factor (rootWeight K a b d) (unit K) qone := by
  intro d
  let Q := level q m i
  have unitAt : Γ ⊢[PRAAx] unitSample Q d ≐ qone := radius_congr (eqb_of_eq (gcd_prime hp hf)) (.eqRefl one)
  exact ((prime_edge q m K p a b zero zero den i hq hm hp).eqTrans (at_level Q K p a b den d hn)).eqTrans
    (qsub_congr (.eqRefl _) (qmul_congr (.eqRefl _) unitAt))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalEulerRealFactorReadback
