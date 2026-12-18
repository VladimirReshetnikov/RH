import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclotomicTower
import IPRADerivations.Analysis.Polynomials.Valuations.PrimePowerDividedDifferences

/-!
# Synthetic division and divided differences on a fixed cyclotomic lattice

Use the highest level H to measure every matrix. At level h≤H the
matrix node is (U^(p^(H−h)))^(1+pi)−I. The comparison costs, expressed
in the original gauge, have denominator (p−1)p^h.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMatrix

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open PrimePowerGauss (denom denom_pos subst_denom)
open RationalBlockTriangular (matAdd_congr_matEq)
open RationalCyclicAction (gridNode subst_gridNode difference)
open RationalCyclotomicLattice (action valid_of_action localValue shift stride stride_eq
  restricted_node restricted_gap measured_shift gap subst_gap)
open RationalLatticeDivisibility (order measured gauge_measured ultrametric)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matAdd_sub_cancel)

local notation "subaction" => RationalCyclotomicLattice.restrict

variable {n : ℕ} {Γ : List (Fm PTm n)} {U m p h H i k X Y Z u v c d : PTm n}

theorem fraction (k : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hh : Γ ⊢[PRAAx] le h H) :
    Γ ⊢[PRAAx] valEq (valFin (stride p H h*k) (denom p H)) (valFin k (denom p h)) := by
  refine valEq_valFin _ _ _ _ (denom_pos H hp.andE₁) (denom_pos h hp.andE₁) ?_
  unfold denom
  ipra_lc -𝔞 (k*pred p)*natEq (stride_eq p hh)

private theorem measured_product (hp : Γ ⊢[PRAAx] prime p)
    (t : Γ ⊢[PRAAx] action p U m H) (hh : Γ ⊢[PRAAx] le h H)
    (x : Γ ⊢[PRAAx] integralRect p X m m)
    (s : Γ ⊢[PRAAx] shift p (difference U m) m Y (stride p H h*k)) :
    let r := order p (difference U m) m X (denom p H)
    Γ ⊢[PRAAx] measured p (difference U m) m (denom p H) (matMul X Y m m m)
      (valAdd (localValue p U m H X) (valFin k (denom p h))) (stride p H h*k+r) := by
  have a := valid_of_action hp t
  have b := measured_shift a s (gauge_measured a x)
  have e := valAdd_congr (valEq_refl (localValue p U m H X)) (fraction k hp hh)
  ipra_cases b as [inf,fin] with [e]
  · exact .orI₁ (.andI (valIsInf_of_inf_valLE inf.andE₁ e.andE₁) inf.andE₂)
  · exact .orI₂ (.andI (valEq_trans (valEq_symm e) fin.andE₁) fin.andE₂)

def inputs (p m X Y Z : PTm n) :=
  integralRect p X m m ⋏ integralRect p Y m m ⋏ integralRect p Z m m
ipra_subst inputs [subst_integralRect]

/-- X = Y − Z·yᵢ with yᵢ the actual matrix node. -/
def synthetic (p U m H h i X Y Z : PTm n) :=
  inputs p m X Y Z ⋏
  matEq X (matSub Y (matMul Z (gridNode (subaction U m p H h) m p i) m m m) m m) m m
ipra_subst synthetic [subst_inputs,subst_matEq,subst_matSub,subst_matMul,subst_gridNode,
  RationalCyclotomicLattice.subst_restrict]

/-- Z·(yᵢ−yᵢ₊ₖ) = X − Y, avoiding any division program. -/
def consecutive (p U m H h i k X Y Z : PTm n) :=
  inputs p m X Y Z ⋏
  matEq (matMul Z (gap (subaction U m p H h) m p i k) m m m) (matSub X Y m m) m m
ipra_subst consecutive [subst_inputs,subst_matEq,subst_matSub,subst_matMul,subst_gap,
  RationalCyclotomicLattice.subst_restrict]

theorem compare_synthetic (hp : Γ ⊢[PRAAx] prime p) (t : Γ ⊢[PRAAx] action p U m H)
    (hh : Γ ⊢[PRAAx] le h H) (s : Γ ⊢[PRAAx] synthetic p U m H h i X Y Z) :
    let a := localValue p U m H X
    let b := localValue p U m H Y
    let c := valAdd (localValue p U m H Z) (valFin one (denom p h))
    Γ ⊢[PRAAx] valLE (valMin b c) a ⋏ valLE (valMin a c) b := by
  have v := valid_of_action hp t
  have a := gauge_measured v s.andE₁.andE₁
  have b := gauge_measured v s.andE₁.andE₂.andE₁
  have c := measured_product hp t hh s.andE₁.andE₂.andE₂ (restricted_node i hp t hh)
  exact .andI (ultrametric v b c a (.orI₂ s.andE₂)) (ultrametric v a c b
    (.orI₁ (matEq_symm (matEq_trans (matAdd_congr_matEq s.andE₂ (matEq_refl _ _ _))
      (matAdd_sub_cancel _ _ _ _)))))

theorem compare_consecutive (hp : Γ ⊢[PRAAx] prime p) (t : Γ ⊢[PRAAx] action p U m H)
    (hh : Γ ⊢[PRAAx] le h H) (small : Γ ⊢[PRAAx] lt (succ k) (pw p h))
    (s : Γ ⊢[PRAAx] consecutive p U m H h i (succ k) X Y Z) :
    Γ ⊢[PRAAx] valLE (valMin (localValue p U m H X) (localValue p U m H Y))
      (valAdd (localValue p U m H Z) (PrimePowerGauss.loss p (denom p h) k)) := by
  have v := valid_of_action hp t
  exact ultrametric v (gauge_measured v s.andE₁.andE₁) (gauge_measured v s.andE₁.andE₂.andE₁)
    (measured_product hp t hh s.andE₁.andE₂.andE₂
      (restricted_gap i hp t hh (Common.one_le_succ _) small)) (.orI₂ s.andE₂)

def weighted (v i d : PTm n) := valAdd v (valFin i d)
ipra_subst weighted [subst_valAdd,subst_valFin]

theorem add_weight (i : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (a : Γ ⊢[PRAAx] valLE (valMin u (weighted c one d)) v) :
    Γ ⊢[PRAAx] valLE (valMin (weighted u i d) (weighted c (succ i) d)) (weighted v i d) := by
  have e := valEq_trans (valAdd_valFin one d i d hd hd)
    (valEq_valFin _ _ (succ i) d (Common.one_le_mul _ _ hd hd) hd (by ipra_ring))
  have b := valEq_trans (valAdd_assoc c _ _) (valAdd_congr (valEq_refl _) e)
  exact valLE_congr (valEq_trans (valMin_add_right _ _ _) (valMin_congr (valEq_refl _) b))
    (valEq_refl _) (valAdd_mono a (valLE_refl _))

#print axioms compare_synthetic
#print axioms compare_consecutive
#print axioms add_weight

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMatrix
