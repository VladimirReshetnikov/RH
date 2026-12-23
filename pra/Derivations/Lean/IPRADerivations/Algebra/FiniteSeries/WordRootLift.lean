import IPRADerivations.Algebra.FiniteSeries.WordFieldRoot
import IPRADerivations.Algebra.FiniteSeries.TowerMonicRoot
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PowerRecovery
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerInverse

/-! # Prime-power roots from a finite field word

A divisor of the group size is automatically prime to the characteristic.
Start with the word for an element of that order. Use the Bézout inverse of the
order in the same monic presentation used for
lifting matrices. The reduction is independent of the precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.Algebra.FiniteSeries.WordPacket

open_ipra
open Coefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra (residueRelation subst_residueRelation)
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open ModularArithmetic (prime_not_dvd_of_succ_power subst_inv)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H m : PTm n}

theorem period_inverse (h : Γ ⊢[PRAAx] WordField.valid p d H)
    (div : Γ ⊢[PRAAx] dvd m (WordField.size p d)) :
    Γ ⊢[PRAAx] rem (m * PowerResidue.inv m p) p ≐ one := by
  have hp := prime_of_test h.andE₁
  have card := WordField.cardinality h
  have nd := prime_not_dvd_of_succ_power p d (WordField.size p d) hp h.andE₂.andE₁
    ((succ_eq_add_one _).eqTrans ((add_comm _ _).eqTrans card.eqSymm))
  have unit : Γ ⊢[PRAAx] neg (dvd p m) :=
    .impI (nd.wk.impE (dvd_trans_all Prf.hyp0 div.wk))
  have cop := Gcd.coprime_symm (gcd_prime hp unit)
  exact (PowerResidue.inv_spec hp.andE₁ cop).eqTrans (Euler.rem_small hp.andE₁ hp.andE₁)

variable [Coefficients]

def rootAt (p d H S T m k : PTm n) :=
  let q := pw p k
  liftedWordRoot q d (residueRelation p q d H) S m (PowerResidue.inv m p)
    (fieldRoot p d H H T m) k

omit [Coefficients] in
ipra_subst rootAt [subst_liftedWordRoot,subst_residueRelation,↓subst_inv,subst_fieldRoot]

variable [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients]

theorem root_at (S T k : PTm n) (h : Γ ⊢[PRAAx] WordField.valid p d H)
    (hk : Γ ⊢[PRAAx] le one k) (hd : Γ ⊢[PRAAx] le two d)
    (hm : Γ ⊢[PRAAx] le one m) (div : Γ ⊢[PRAAx] dvd m (WordField.size p d)) :
    let q := pw p k
    let z := rootAt p d H S T m k
    Γ ⊢[PRAAx] coeffScale q d one z ≐ z ⋏
      separatedPowers q d (residueRelation p q d H) S z m ⋏
      coeffScale p d one z ≐ coeffScale p d one (fieldRoot p d H H T m) := by
  have sep := field_root T m h (.eqRefl H) hm div
  exact monic_lifted_root p k d H S T m _ _ (WordField.base h) hk hd
    h.andE₂.andE₂.andE₁ hm (period_inverse h div) sep

#print axioms period_inverse
#print axioms root_at

end LeanProofs.IPRA.Algebra.FiniteSeries.WordPacket
