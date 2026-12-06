import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrimeWindowPolynomialLift
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Euler

/-! Compute unit square roots in the kernel of reduction from (M^k) to (M^2). -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowSquareLift

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Euler (gcd_positive_of_right gcd_remainder_left)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (coprime_pow)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_mul' dvd_self' eq_of_dvd' eq_one_of_dvd_one)
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr rem_mul_congr2)
open LeanProofs.IPRA.DiophantineNumberTheory.QuarticStep (congrGcd)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_mul_right_congr)
open PrimeWindowPolynomialLift (iterate lift subst_iterate)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev four : PTm n := two*two

private def target (M u : PTm n) : PTm n := M*quo M four*quo u (M*M)
ipra_subst target [subst_ap2, PTm.subst_mul]

private def candidate (M k u : PTm n) : PTm n := one+two*iterate (pw M k) (target M u) k
ipra_subst candidate [subst_ap2, PTm.subst_add, PTm.subst_mul, subst_iterate, subst_target]

/-- A square-root candidate in the canonical bounded representative range. -/
def root (M k u : PTm n) : PTm n := rem (candidate M k u) (pw M k)
ipra_subst root [subst_ap2, subst_candidate]

private theorem gcd_conductor (M c : PTm n) (hM : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (hc : Γ ⊢[PRAAx] dvd M c) : Γ ⊢[PRAAx] gcd (one+two*c) M ≐ one := by
  have hEven : Γ ⊢[PRAAx] rem (two*c) M ≐ rem zero M :=
    (congrAp2 remF (mul_comm two c) (.eqRefl M)).eqTrans
      ((dvd_mul' hM two hc).eqTrans (rem_zero M).eqSymm)
  have res : Γ ⊢[PRAAx] rem (one+two*c) M ≐ rem one M :=
    (rem_add_congr hM (.eqRefl (rem one M)) hEven).eqTrans
      (congrAp2 remF (add_zero one) (.eqRefl M))
  have hG := gcd_positive_of_right (Γ := Γ) (a := one) hM
  exact (gcd_remainder_left hM (one+two*c)).eqSymm.eqTrans
    ((congrGcd res (.eqRefl M)).eqTrans
      ((gcd_remainder_left hM one).eqTrans (eq_one_of_dvd_one hG (gcd_dvd_at hG).andE₁)))

/-- Every residue congruent to one modulo (M^2) is the square
of a computed unit modulo (M^k) when four divides (M). -/
theorem root_spec (M k u : PTm n) (hM : Γ ⊢[PRAAx] le one M)
    (h4 : Γ ⊢[PRAAx] dvd four M) (hk : Γ ⊢[PRAAx] le one k)
    (hu : Γ ⊢[PRAAx] rem u (M*M) ≐ one) :
    let P := pw M k
    let x := root M k u
    Γ ⊢[PRAAx] lt x P ⋏ (gcd x P ≐ one) ⋏ (rem (x*x) P ≐ rem u P) := by
  let P := pw M k
  let U := target M u
  let c := iterate P U k
  let a := candidate M k u
  let x := root M k u
  have hMpos := Common.pos_of_one_le hM
  have hP := Common.pos_of_one_le (pw_one_le hM k)
  have hM2 := Common.pos_of_one_le (Common.one_le_mul M M hM hM)
  have h4pos : Γ ⊢[PRAAx] (four : PTm n) ≐ succ (pred four) :=
    Common.pos_of_one_le (Common.one_le_mul two two Common.one_le_two Common.one_le_two)
  have uExact : Γ ⊢[PRAAx] u ≐ one+U*four := by
    have hSplit := (div_mod_at (x := u) hM2).andE₁
    have hFactor := eq_of_dvd' h4pos h4
    dsimp only [U, target]
    ipra_lc natEq hSplit + natEq hu + 𝔞 M*𝔞 (quo u (M*M))*natEq hFactor
  have hU : Γ ⊢[PRAAx] dvd M U := by
    dsimp only [U, target]
    exact dvd_mul' hMpos _ (dvd_mul' hMpos _ (dvd_self' hMpos))
  have hc := lift M U k hM hU hk
  have aPos : Γ ⊢[PRAAx] a ≐ succ (pred a) := Common.pos_of_one_le (le_add_right one (two*c))
  have aUnit : Γ ⊢[PRAAx] gcd a P ≐ one := coprime_pow aPos (gcd_conductor M c hMpos hc.andE₁) k
  have xUnit : Γ ⊢[PRAAx] gcd x P ≐ one := (gcd_remainder_left hP a).eqTrans aUnit
  have aSq : Γ ⊢[PRAAx] a*a ≐ one+(c+c*c)*four := by
    dsimp only [a, candidate, c, U, P]
    ipra_ring
  have congruent : Γ ⊢[PRAAx] rem (a*a) P ≐ rem u P :=
    (congrAp2 remF aSq (.eqRefl P)).eqTrans
      ((rem_add_congr hP (.eqRefl (rem one P)) (rem_mul_right_congr four hP hc.andE₂)).eqTrans
        (congrAp2 remF uExact.eqSymm (.eqRefl P)))
  have xRem := Division.rem_idempotent (x := a) hP
  exact .andI (div_mod_at (x := a) hP).andE₂
    (.andI xUnit ((rem_mul_congr2 hP xRem xRem).eqTrans congruent))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowSquareLift
