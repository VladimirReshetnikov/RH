import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicLine.Axis
import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicLine.Factors
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticePowerDistance

/-!
# A norm relation restricted to the first coordinate

Assume the value on (Z,I,…,I), after multiplication by a fixed
power of Z, factors as an ordered product of univariate polynomials
in Z−I. It suffices to know this at p-power roots of unity. At
every such point the product valuation bounds the source cost.
-/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicLine

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open CyclotomicAverage (root root_period node)
open CyclotomicMultivariate (initial sourceCost integral_initial integral_increment)
open RationalCyclicAction (power power_integral subst_power period_multiple commutes subst_commutes difference
  subst_difference commute_difference commute_power flip)
open RationalCyclotomicLattice (action valid_of_action localValue stride_eq)
open RationalLatticeDivisibility (gauge_le_of_left_factor)
open RationalMatrixAlgebra
open RationalMatrixHorner (subst_point)
open RationalMatrixHorner.Multivariate (value subst_value integralPolynomial value_integral increment subst_increment)
open RationalMatrixTraceAndProjectors (matSub subst_matSub)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p U m H h i P s d A N F e G L D₀ : PTm n}

def lineValue (m P s d Y : PTm n) := value m P (increment m (axis m Y s) s s) s d
ipra_subst lineValue [subst_value,subst_increment,subst_axis]

def factored (m A N F Y : PTm n) :=
  product polynomials m N (parameters A F zero one) (succ F) Y
ipra_subst factored [subst_product,subst_parameters]

theorem forget_budgets (m A N F β L K Y : PTm n) :
    Γ ⊢[PRAAx] product polynomials m N (parameters A F β L) K Y ≐
      product polynomials m N (parameters A F zero one) K Y := by
  ipra_binduct K using [subst_product,subst_parameters]
  · ipra_rw [product_zero,product_zero]
  · ipra_step [ih] using [subst_product,subst_parameters]
    ipra_rw [product_succ,product_succ,polynomials_at,polynomials_at,ih] using [subst_matMul,subst_point]

def normRelation (p U m P s d A N F e G : PTm n) :=
  let Z := var (n := n+1) 0
  let Y := matSub Z (identityMat (Syn.shift m)) (Syn.shift m) (Syn.shift m)
  Fm.all (integralRect (Syn.shift p) Z (Syn.shift m) (Syn.shift m) ⟶
    commutes Z (difference (Syn.shift U) (Syn.shift m)) (Syn.shift m) ⟶
    matEq (power Z (Syn.shift m) (pw (Syn.shift p) (Syn.shift G))) (identityMat (Syn.shift m))
      (Syn.shift m) (Syn.shift m) ⟶
    matEq (factored (Syn.shift m) (Syn.shift A) (Syn.shift N) (Syn.shift F) Y)
      (matMul (power Z (Syn.shift m) (Syn.shift e))
        (lineValue (Syn.shift m) (Syn.shift P) (Syn.shift s) (Syn.shift d) Y)
        (Syn.shift m) (Syn.shift m) (Syn.shift m)) (Syn.shift m) (Syn.shift m))
ipra_subst normRelation [subst_integralRect,subst_commutes,subst_difference,subst_matEq,subst_power,
  subst_identityMat,subst_factored,subst_matSub,subst_matMul,subst_lineValue,Syn.subst_shift,Syn.shift_subst]

theorem relation_at (i : PTm n) (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] action p U m H)
    (lo : Γ ⊢[PRAAx] lt h D₀) (hi : Γ ⊢[PRAAx] le D₀ H) (big : Γ ⊢[PRAAx] le D₀ G)
    (a : Γ ⊢[PRAAx] normRelation p U m P s d A N F e G) :
    let Z := root p U m H h i
    let Y := node p U m H h i
    Γ ⊢[PRAAx] matEq (factored m A N F Y) (matMul (power Z m e) (lineValue m P s d Y) m m m) m m := by
  have z : Γ ⊢[PRAAx] integralRect p (root p U m H h i) m m :=
    power_integral _ _ _ _ hp (power_integral _ _ _ _ hp u.andE₁)
  have c : Γ ⊢[PRAAx] commutes (root p U m H h i) (difference U m) m :=
    commute_difference (flip (commute_power _ (commute_power _ (matEq_refl _ _ _))))
  have q : Γ ⊢[PRAAx] matEq (power (root p U m H h i) m (pw p G)) (identityMat m) m m := by
    ipra_rw [(stride_eq p big).eqTrans (mul_comm _ _)] using [subst_matEq,subst_power]
    exact period_multiple _ (root_period i hp u lo hi)
  ipra_specialize a at (root p U m H h i) as f with [z,c,q] using [normRelation,subst_integralRect,subst_commutes,
    subst_difference,subst_matEq,subst_power,subst_identityMat,subst_factored,subst_matSub,subst_matMul,
    subst_lineValue,pw]
  exact f

theorem source_le_product {β D : PTm n} (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] action p U m H)
    (lo : Γ ⊢[PRAAx] lt h D₀) (hi : Γ ⊢[PRAAx] le D₀ H) (big : Γ ⊢[PRAAx] le D₀ G)
    (a : Γ ⊢[PRAAx] normRelation p U m P s d A N F e G)
    (x : Γ ⊢[PRAAx] integralPolynomial p m P d)
    (v : Γ ⊢[PRAAx] initial p U m H (axis m (node p U m H h i) s) s one L)
    (t : Γ ⊢[PRAAx] integralRect p
      (product polynomials m N (parameters A F β D) (succ F) (node p U m H h i)) m m) :
    let Y := node p U m H h i
    Γ ⊢[PRAAx] valLE (sourceCost p U m H P (axis m Y s) s d)
      (localValue p U m H (product polynomials m N (parameters A F β D) (succ F) Y)) := by
  have z : Γ ⊢[PRAAx] integralRect p (power (root p U m H h i) m e) m m :=
    power_integral _ _ _ _ hp (power_integral _ _ _ _ hp (power_integral _ _ _ _ hp u.andE₁))
  refine gauge_le_of_left_factor (valid_of_action hp u) z
    (value_integral hp x (integral_increment hp (integral_initial v))) t ?_
  ipra_rw [forget_budgets] using [subst_matEq]
  exact relation_at i hp u lo hi big a

#print axioms forget_budgets
#print axioms relation_at
#print axioms source_le_product

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicLine
