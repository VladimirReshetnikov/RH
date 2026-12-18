import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclotomicGrid
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeGauge

/-!
# Local valuation comparisons for the cyclotomic grid

For the computed lattice gauge, ordinary matrix equalities in synthetic
division and in consecutive divided differences imply the local
ultrametric bounds. No valuation hypotheses on the tableau are used.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.Analysis.RationalCyclotomicLattice

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimePartSum (part)
open Polynomials.Valuations
open RationalBlockTriangular (matAdd matAdd_congr_matEq matMul_zero_left)
open RationalCyclicAction (gridNode difference subst_difference orbit_zero_of_period prime_period)
open RationalLatticeDivisibility (valid gauge subst_gauge measured gauge_measured ultrametric
  depth subst_depth order)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matAdd_sub_cancel)
open RationalMatrixValuation (cyclotomic_divisible)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U W X Y Z m p h i k r d u : PTm n}

theorem valid_of_action (hp : Γ ⊢[PRAAx] prime p) (t : Γ ⊢[PRAAx] action p U m h) :
    Γ ⊢[PRAAx] valid p (difference U m) m (pred p*pw p h) := by
  have q := Order.le_of_lt_succ (a := one)
    (le_congr (.eqRefl two) (Common.pos_of_two_le hp.andE₁) hp.andE₁)
  have d := Common.one_le_mul _ _ q (pw_one_le (le_trans Common.one_le_two hp.andE₁) h)
  have b := (radius hp t).andE₁
  have e := cyclotomic_divisible h hp t.andE₁
    (orbit_zero_of_period (prime_period h t.andE₂.andE₁) t.andE₂.andE₂)
  exact .andI hp (.andI d (.andI b (.andI b.andE₁ e)))

theorem measured_shift (a : Γ ⊢[PRAAx] valid p W m d)
    (s : Γ ⊢[PRAAx] shift p W m Y k) (x : Γ ⊢[PRAAx] measured p W m d X u r) :
    Γ ⊢[PRAAx] measured p W m d (matMul X Y m m m) (valAdd u (valFin k d)) (k+r) := by
  ipra_cases x as [inf,fin] with [a,s]
  · exact .orI₁ (.andI (valAdd_inf_left _ inf.andE₁)
      (matEq_trans (matMul_congr_left _ _ _ _ inf.andE₂) (matMul_zero_left _ _ _ _)))
  · have hd := a.andE₂.andE₁
    have w := a.andE₂.andE₂.andE₁
    refine .orI₂ (.andI ?_ (.andI (raise a.andE₁ w s fin.andE₂.andE₁) (.impI ?_)))
    · refine valEq_trans (valAdd_congr fin.andE₁ (valEq_refl _)) (valEq_trans
        (valAdd_valFin _ _ _ _ hd hd) (valEq_valFin _ _ _ _ (Common.one_le_mul _ _ hd hd) hd ?_))
      ipra_ring
    · refine fin.andE₂.andE₂.wk.impE (lower a.andE₁.wk w.wk s.wk ?_)
      ipra_rw [add_succ] using [subst_depth]
      exact Prf.hyp0

/-- Local gauge in units of vₚ(p)=1. -/
def localValue (p U m h X : PTm n) := gauge p (difference U m) m (pred p*pw p h) X
ipra_subst localValue [subst_gauge,subst_difference]

theorem node_comparison (i : PTm n) (hp : Γ ⊢[PRAAx] prime p) (t : Γ ⊢[PRAAx] action p U m h)
    (x : Γ ⊢[PRAAx] integralRect p X m m) (y : Γ ⊢[PRAAx] integralRect p Y m m)
    (z : Γ ⊢[PRAAx] integralRect p Z m m)
    (e : Γ ⊢[PRAAx] matEq X (matSub Y (matMul Z (gridNode U m p i) m m m) m m) m m) :
    let a := localValue p U m h X
    let b := localValue p U m h Y
    let c := valAdd (localValue p U m h Z) (valFin one (pred p*pw p h))
    Γ ⊢[PRAAx] valLE (valMin b c) a ⋏ valLE (valMin a c) b := by
  have v := valid_of_action hp t
  have a := gauge_measured v x
  have b := gauge_measured v y
  have c := measured_shift v (node_shift i hp t) (gauge_measured v z)
  exact .andI (ultrametric v b c a (.orI₂ e)) (ultrametric v a c b
    (.orI₁ (matEq_symm (matEq_trans (matAdd_congr_matEq e (matEq_refl _ _ _))
      (matAdd_sub_cancel _ _ _ _)))))

theorem gap_comparison (i : PTm n) (hp : Γ ⊢[PRAAx] prime p) (t : Γ ⊢[PRAAx] action p U m h)
    (hk : Γ ⊢[PRAAx] le one k) (small : Γ ⊢[PRAAx] lt k (pw p h))
    (x : Γ ⊢[PRAAx] integralRect p X m m) (y : Γ ⊢[PRAAx] integralRect p Y m m)
    (z : Γ ⊢[PRAAx] integralRect p Z m m)
    (e : Γ ⊢[PRAAx] matEq (matMul Z (gap U m p i k) m m m) (matSub X Y m m) m m) :
    Γ ⊢[PRAAx] valLE (valMin (localValue p U m h X) (localValue p U m h Y))
      (valAdd (localValue p U m h Z) (valFin (p*part p k) (pred p*pw p h))) := by
  have v := valid_of_action hp t
  exact ultrametric v (gauge_measured v x) (gauge_measured v y)
    (measured_shift v (gap_shift i hp t hk small) (gauge_measured v z)) (.orI₂ e)

#print axioms valid_of_action
#print axioms measured_shift
#print axioms node_comparison
#print axioms gap_comparison

end LeanProofs.IPRA.Analysis.RationalCyclotomicLattice
