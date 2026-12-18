import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclotomicUnits
import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicAverage.Specialization

/-!
# Rewriting powers of a common cyclotomic root

If j=pᵛa with p∤a, the j-th power in column i at level h is the
same column of the grid for Uᵃ at level h−v. This compares the
powers without extracting any j-th roots at the initial points.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicPowers

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimePartSum (part subst_part val_lt)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val cof_eq cof_not_dvd lt_pw)
open CyclotomicAverage (root)
open RationalCyclicAction (power subst_power power_mul exponent)
open RationalCyclotomicLattice (action stride unit_action)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {p U m H h j M : PTm n}

def unitPart (p j : PTm n) := quo j (part p j)
def turn (p U m j : PTm n) := power U m (unitPart p j)
def down (p h j : PTm n) := monus h (val p j)
ipra_subst unitPart [quo,subst_ap2,subst_part]
ipra_subst turn [subst_power,subst_unitPart]
ipra_subst down [val,subst_ap2]

theorem turn_action (hp : Γ ⊢[PRAAx] prime p) (s : Γ ⊢[PRAAx] action p U m H)
    (hj : Γ ⊢[PRAAx] le one j) : Γ ⊢[PRAAx] action p (turn p U m j) m H :=
  unit_action hp s (cof_not_dvd hp.andE₁ (Common.pos_of_one_le hj))

theorem order_lt (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] le one j) (b : Γ ⊢[PRAAx] le j M) :
    Γ ⊢[PRAAx] lt (val p j) M :=
  val_lt hp hj (lt_of_le_of_lt b (lt_pw hp M))

theorem down_le (p h j : PTm n) : Γ ⊢[PRAAx] le (down p h j) h :=
  Common.monus_le_self _ _

theorem prefix_le (hp : Γ ⊢[PRAAx] le two p) (hj : Γ ⊢[PRAAx] le one j)
    (b : Γ ⊢[PRAAx] le j M) (hm : Γ ⊢[PRAAx] le M h) :
    Γ ⊢[PRAAx] le (monus h M) (down p h j) := by
  have a := le_of_lt (order_lt hp hj b)
  unfold down
  ipra_le sl a with natEq (eq_add_of_le hm) - natEq (eq_add_of_le (le_trans a hm))

theorem power_stride (hp : Γ ⊢[PRAAx] le two p)
    (v : Γ ⊢[PRAAx] le (val p j) h) (b : Γ ⊢[PRAAx] le h H) :
    Γ ⊢[PRAAx] stride p H (down p h j) * unitPart p j ≐ stride p H h * j := by
  have e : Γ ⊢[PRAAx] monus H (down p h j) ≐ monus H h + val p j := by
    unfold down
    ipra_lc natEq (eq_add_of_le b) + natEq (eq_add_of_le v) -
      natEq (eq_add_of_le (le_trans (Common.monus_le_self h (val p j)) b))
  unfold stride unitPart part
  ipra_rw [e,pw_add] using [pw,subst_ap2]
  ipra_lc -𝔞 (pw p (monus H h))*natEq (cof_eq (m := j) hp)

theorem root_power (U m i : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (v : Γ ⊢[PRAAx] le (val p j) h) (b : Γ ⊢[PRAAx] le h H) :
    Γ ⊢[PRAAx] matEq (root p (turn p U m j) m H (down p h j) i)
      (power (root p U m H h i) m j) m m := by
  refine matEq_trans (power_mul _ _ _ _) (matEq_trans (power_mul _ _ _ _)
    (matEq_trans ?_ (matEq_symm (matEq_trans (power_mul _ _ _ _) (power_mul _ _ _ _)))))
  have e : Γ ⊢[PRAAx] exponent p i * stride p H (down p h j) * unitPart p j ≐
      j * exponent p i * stride p H h := by ipra_lc 𝔞 (exponent p i)*natEq (power_stride hp v b)
  ipra_rw [e] using [subst_matEq,subst_power]
  exact matEq_refl _ _ _

#print axioms turn_action
#print axioms order_lt
#print axioms prefix_le
#print axioms power_stride
#print axioms root_power

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicPowers
