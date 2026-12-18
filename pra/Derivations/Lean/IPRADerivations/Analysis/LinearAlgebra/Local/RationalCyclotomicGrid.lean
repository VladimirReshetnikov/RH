import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclotomicLattice

/-!
# Exact effects of the nodes and their gaps on the cyclotomic filtration

Depth measures containment in powers of the row lattice of W=I−U.
A node raises depth by one, and a gap of k indices raises it by
p·p^vₚ(k). Both implications hold for every matrix multiplied on
the right. In particular these comparisons are valid also when
a determinant valuation alone would fail the ultrametric inequality.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalCyclotomicLattice

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimePartSum (part)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open RationalBlockTriangular (integralRect_matNeg)
open RationalCyclicAction (power power_integral commutes flip commute_difference commute_power commute_id
  gridNode subst_gridNode grid_distance grid_radius exponent exponent_unit exponent_distance
  power_gap step_order val_step subst_commutes subst_difference)
open RationalLatticeDivisibility (basis subst_basis power_basis depth subst_depth transfer
  depth_mul depth_cancel left_mul)
open RationalLocalExceptional (matMul_neg_left)
open RationalLocalModuleLength (subModLattice subst_subModLattice)
open RationalLocalTiltingDescent (integralRect_matSub matSub_common_right)
open private matSub_anti from IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalTiltingDescent
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_congr_matEq matMul_sub_left matMul_sub_right)
open RationalPrimeValuation (value)
open RationalPrimeValuationOrder (zle_antisymm)
open RationalScalarDeterminantGaussianEmbedding (determinant)

local notation "δ" => RationalCyclicAction.difference

variable {n : ℕ} {Γ : List (Fm PTm n)} {U W X Y Z m p h i k r : PTm n}

/-- A commuting operator that acts on the filtration like W^k. -/
def shift (p W m Y k : PTm n) :=
  basis p Y m ⋏ commutes Y W m ⋏ depth p W m Y k ⋏ subModLattice p (power W m k) Y m
ipra_subst shift [subst_basis,subst_commutes,subst_depth,subst_subModLattice,RationalCyclicAction.subst_power]

theorem raise (hp : Γ ⊢[PRAAx] prime p) (w : Γ ⊢[PRAAx] basis p W m)
    (s : Γ ⊢[PRAAx] shift p W m Y k) (x : Γ ⊢[PRAAx] depth p W m X r) :
    Γ ⊢[PRAAx] depth p W m (matMul X Y m m m) (k+r) :=
  depth_mul hp w s.andE₂.andE₁ x s.andE₂.andE₂.andE₁

theorem lower (hp : Γ ⊢[PRAAx] prime p) (w : Γ ⊢[PRAAx] basis p W m)
    (s : Γ ⊢[PRAAx] shift p W m Y k)
    (xy : Γ ⊢[PRAAx] depth p W m (matMul X Y m m m) (k+r)) :
    Γ ⊢[PRAAx] depth p W m X r :=
  depth_cancel hp w s.andE₂.andE₁ s.andE₁ s.andE₂.andE₂.andE₂ xy

private theorem commute_sub (a : Γ ⊢[PRAAx] commutes X W m)
    (b : Γ ⊢[PRAAx] commutes Y W m) : Γ ⊢[PRAAx] commutes (matSub X Y m m) W m :=
  matEq_trans (matMul_sub_left _ _ _ _ _ _)
    (matEq_trans (matSub_congr_matEq a b) (matEq_symm (matMul_sub_right _ _ _ _ _ _)))

theorem shift_of_value (hp : Γ ⊢[PRAAx] prime p) (t : Γ ⊢[PRAAx] action p U m h)
    (y : Γ ⊢[PRAAx] basis p Y m) (c : Γ ⊢[PRAAx] commutes Y (δ U m) m)
    (a : Γ ⊢[PRAAx] depth p (δ U m) m Y k)
    (v : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (pred p*pw p h)*value p (determinant Y m)) (ZT.ofNat (m*k))) :
    Γ ⊢[PRAAx] shift p (δ U m) m Y k := by
  have w := radius hp t
  have b := power_basis k hp w.andE₁
  have q := Order.le_of_lt_succ (a := one)
    (le_congr (.eqRefl two) (Common.pos_of_two_le hp.andE₁) hp.andE₁)
  have d := Common.one_le_mul _ _ q (pw_one_le (le_trans Common.one_le_two hp.andE₁) h)
  refine .andI y (.andI c (.andI a (RationalLatticeDivisibility.reverse hp y b.andE₁ a
    (zle_antisymm (PolynomialBisection.zle_scale_cancel d ?_) (PolynomialBisection.zle_scale_cancel d ?_)))))
  · ipra_zle sl (le_refl zero) with 𝔞 (pred p*pw p h)*ZT.toZ_eq b.andE₂ +
      𝔞 k*ZT.toZ_eq w.andE₂ - ZT.toZ_eq v
  · ipra_zle sl (le_refl zero) with -𝔞 (pred p*pw p h)*ZT.toZ_eq b.andE₂ -
      𝔞 k*ZT.toZ_eq w.andE₂ + ZT.toZ_eq v

theorem node_integral (i : PTm n) (hp : Γ ⊢[PRAAx] prime p) (t : Γ ⊢[PRAAx] action p U m h) :
    Γ ⊢[PRAAx] integralRect p (gridNode U m p i) m m :=
  integralRect_matSub hp (power_integral _ _ _ _ hp t.andE₁) (integralRect_identityMat _ _ hp)

theorem node_commutes (U m p i : PTm n) :
    Γ ⊢[PRAAx] commutes (gridNode U m p i) (δ U m) m :=
  commute_sub (commute_difference (flip (commute_power _ (matEq_refl _ _ _)))) (flip (commute_id _ _))

theorem node_shift (i : PTm n) (hp : Γ ⊢[PRAAx] prime p) (t : Γ ⊢[PRAAx] action p U m h) :
    Γ ⊢[PRAAx] shift p (δ U m) m (gridNode U m p i) one := by
  have e := exponent_unit i hp.andE₁
  have a := shift_depth hp t (le_congr e.eqSymm (.eqRefl _) (zero_le _))
  ipra_rw [e,pw_zero] at a using [subst_depth]
  have v := grid_radius i hp t.andE₂.andE₁ t.andE₂.andE₂
  refine shift_of_value hp t (.andI (node_integral i hp t) v.andE₁) (node_commutes _ _ _ _) ?_ ?_
  · refine transfer hp (matSub_anti _ _ _ _) ?_
    exact integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
      (matMul_neg_left _ _ _ _ _) (integralRect_matNeg _ _ _ _ hp a)
  · ipra_rw [Common.mul_one_right] using [ZT.subst_eq,ZT.subst_ofNat]
    exact v.andE₂

def gap (U m p i k : PTm n) :=
  matSub (gridNode U m p i) (gridNode U m p (i+k)) m m
ipra_subst gap [subst_matSub,subst_gridNode]

theorem gap_shift (i : PTm n) (hp : Γ ⊢[PRAAx] prime p) (t : Γ ⊢[PRAAx] action p U m h)
    (hk : Γ ⊢[PRAAx] le one k) (small : Γ ⊢[PRAAx] lt k (pw p h)) :
    Γ ⊢[PRAAx] shift p (δ U m) m (gap U m p i k) (p*part p k) := by
  have a := shift_depth hp t (step_order hp hk small)
  ipra_rw [val_step hp hk,pw_succ p (val p k),mul_comm (pw p (val p k)) p] at a using [subst_depth]
  have v := grid_distance i hp t.andE₂.andE₁ t.andE₂.andE₂ hk small
  refine shift_of_value hp t
    (.andI (integralRect_matSub hp (node_integral _ hp t) (node_integral _ hp t)) v.andE₁)
    (commute_sub (node_commutes _ _ _ _) (node_commutes _ _ _ _)) ?_ v.andE₂
  refine transfer hp (matSub_common_right _ _ _ _ _) ?_
  ipra_rw [exponent_distance] using [subst_depth,subst_matSub,RationalCyclicAction.subst_power]
  exact transfer hp (power_gap _ _ _ _) (left_mul hp (power_integral _ _ _ _ hp t.andE₁) a)

#print axioms raise
#print axioms lower
#print axioms node_shift
#print axioms gap_shift

end LeanProofs.IPRA.Analysis.RationalCyclotomicLattice
