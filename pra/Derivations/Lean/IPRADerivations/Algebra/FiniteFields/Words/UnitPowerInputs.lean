import IPRADerivations.Algebra.FiniteFields.Words.InertPairEvaluation
import IPRADerivations.Algebra.FiniteFields.Words.OppositeOrderAction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.OppositeOrderPairs

/-! # Finite-field inputs for signed evaluation

Choose the roots in the computed degree. Separate the field data
used for vanishing from the extra dimension identity needed to
turn the evaluation map into a square matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Algebra.FiniteFields.UnitPowers

open_ipra
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot)
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open WordField (valid subst_valid member subst_member order subst_order power subst_power plus subst_plus)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open ReducedResidues.UnitOrbit (cycleCount)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H z b D δ j : PTm n}

def signedOrbit (p d H z b D : PTm n) :=
  valid p d H ⋏ member p d z ⋏ order p d H z ≐ D ⋏ le one D ⋏ gcd p D ≐ one ⋏
    lt b (pw p d) ⋏ plus p d b (power p d H b p) ≐ zero ⋏ neg (b ≐ power p d H b p)

ipra_subst signedOrbit [subst_valid,subst_member,subst_order,↓Gcd.subst_gcd,
  subst_plus,subst_power,neg,pw,subst_ap2]

theorem orbit_of_inert (h : Γ ⊢[PRAAx] valid p d H) (hz : Γ ⊢[PRAAx] member p d z)
    (ord : Γ ⊢[PRAAx] order p d H z ≐ D) (hD : Γ ⊢[PRAAx] le one D)
    (cop : Γ ⊢[PRAAx] gcd p D ≐ one) (hb : Γ ⊢[PRAAx] lt b (pw p d))
    (miss : Γ ⊢[PRAAx] noRoot p δ)
    (sq : Γ ⊢[PRAAx] WordField.mul p d H b b ≐ rem (pred p * δ) p) :
    Γ ⊢[PRAAx] signedOrbit p d H z b D :=
  .andI h (.andI hz (.andI ord (.andI hD (.andI cop (.andI hb
    (.andI (inert_conjugate h miss hb sq) (WordField.inert_distinct h hb miss sq)))))))

theorem opposite_orbit (f : PTm 2) (x : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hD : Γ ⊢[PRAAx] le one D) (nd : Γ ⊢[PRAAx] neg (dvd p D))
    (small : Γ ⊢[PRAAx] neg (dvd (pw two j) (p+one))) (large : Γ ⊢[PRAAx] dvd (pw two j) D)
    (miss : Γ ⊢[PRAAx] noRoot p δ) :
    let d := OppositeOrder.order p D
    let H := firstMonicIrreducibleWord p d
    let z := WordField.orderRoot p d H D
    let b := scalarRoot p d H (rem (pred p * δ) p)
    Γ ⊢[PRAAx] signedOrbit p d H z b D ⋏ d * cycleCount f D (p*p) x ≐ two * phi D := by
  have cop := gcd_prime hp nd
  have even := OppositeOrder.dyadic_even hD cop small large
  have div := OddPowerPeriod.divides p D j small large
  have odd := HalfPeriodBit.odd_of_unit
    (dvd_trans_all (dvd_mul_all (OddPowerPeriod.width p) (dvd_refl two)) div) cop
  have h := opposite_field D hp
  have root := opposite_root hp hD cop even
  have pair := inert_square_pair h odd even miss
  exact .andI (orbit_of_inert h root.andE₁ root.andE₂ hD cop pair.andE₁.andE₁ miss
    pair.andE₂.andE₂.andE₁) (OppositeOrder.paired_dimension f x hD cop even)

#print axioms orbit_of_inert
#print axioms opposite_orbit

end LeanProofs.IPRA.Algebra.FiniteFields.UnitPowers
