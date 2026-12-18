import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclotomicGauge

/-!
# All lower cyclotomic grids in one lattice

Fix U of order p^(H+1) and use W=I−U to measure every coefficient.
The level h≤H action is V=U^(p^(H−h)). A shift of r steps for I−V
has exactly r·p^(H−h) steps in the original lattice. Consequently
the coefficient gauge can be fixed before choosing the grid level.
-/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalCyclotomicLattice

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimePartSum (part)
open RationalCyclicAction (power subst_power power_zero power_succ power_mul power_integral
  commutes subst_commutes flip commute_power commute_difference commute_id gridNode
  grid_radius grid_distance)
open private commute_sub from IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclotomicGrid
open RationalLatticeDivisibility (basis subst_basis power_basis depth subst_depth depth_zero
  depth_mul transfer)
open RationalLocalModuleLength (subModLattice_trans)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub_congr_matEq)
open RationalPrimeValuation (value nonzero congr_value)
open RationalScalarDeterminantGaussianEmbedding (determinant)

local notation "δ" => RationalCyclicAction.difference

variable {n : ℕ} {Γ : List (Fm PTm n)} {U V W Y m p h H k r : PTm n}

def stride (p H h : PTm n) := pw p (monus H h)
def restrict (U m p H h : PTm n) := power U m (stride p H h)
ipra_subst stride
ipra_subst restrict [subst_power,subst_stride]

theorem product_depth (r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (w : Γ ⊢[PRAAx] basis p W m) (c : Γ ⊢[PRAAx] commutes V W m)
    (a : Γ ⊢[PRAAx] depth p W m V k) :
    Γ ⊢[PRAAx] depth p W m (power V m r) (k*r) := by
  ipra_binduct r using [subst_depth,subst_power]
  · ipra_rw [power_zero,mul_zero] using [subst_depth]
    exact depth_zero _ hp (integralRect_identityMat _ _ hp)
  · ipra_step [ih] with [hp,w,c,a] using
      [subst_prime,subst_basis,subst_commutes,subst_depth,subst_power]
    ipra_rw [power_succ,mul_succ] using [subst_depth]
    exact depth_mul hp w (flip (commute_power _ (flip c))) a ih

theorem stride_eq (p : PTm n) (hh : Γ ⊢[PRAAx] le h H) :
    Γ ⊢[PRAAx] pw p H ≐ pw p h * stride p H h :=
  (congrAp2 powF (eq_add_of_le hh) (.eqRefl p)).eqTrans (pw_add _ _ _)

theorem restrict_power (U m p : PTm n) (hh : Γ ⊢[PRAAx] le h H) :
    Γ ⊢[PRAAx] matEq (power (restrict U m p H h) m (pw p h)) (power U m (pw p H)) m m := by
  refine matEq_trans (power_mul _ _ _ _) ?_
  ipra_rw [← stride_eq p hh] using [subst_matEq,subst_power]
  exact matEq_refl _ _ _

theorem restrict_action (hp : Γ ⊢[PRAAx] prime p)
    (t : Γ ⊢[PRAAx] action p U m H) (hh : Γ ⊢[PRAAx] le h H) :
    Γ ⊢[PRAAx] action p (restrict U m p H h) m h := by
  have eq : Γ ⊢[PRAAx] pw p (succ h)*stride p H h ≐ pw p (succ H) := by
    ipra_lc 𝔞 (stride p H h)*natEq (pw_succ p h) - 𝔞 p*natEq (stride_eq p hh) -
      natEq (pw_succ p H)
  have s := power_mul (Γ := Γ) U m (stride p H h) (pw p (succ h))
  ipra_rw [eq] at s using [subst_matEq,subst_power]
  have e := determinant_congr_matEq _ _ _ (matSub_congr_matEq
    (matEq_refl (identityMat m) m m) (restrict_power U m p hh))
  exact .andI (power_integral _ _ _ _ hp t.andE₁) (.andI (matEq_trans s t.andE₂.andE₁)
    (congr_value _ _ _ hp t.andE₂.andE₂ e).andE₁)

theorem restrict_commutes (U m p H h : PTm n) :
    Γ ⊢[PRAAx] commutes (δ (restrict U m p H h) m) (δ U m) m :=
  commute_difference (flip (commute_difference (commute_power _ (matEq_refl _ _ _))))

theorem restrict_depth (hp : Γ ⊢[PRAAx] prime p)
    (t : Γ ⊢[PRAAx] action p U m H) (hh : Γ ⊢[PRAAx] le h H)
    (d : Γ ⊢[PRAAx] depth p (δ (restrict U m p H h) m) m Y r) :
    Γ ⊢[PRAAx] depth p (δ U m) m Y (stride p H h*r) := by
  have w := (radius hp t).andE₁
  have a := frobenius_depth hp t (Common.monus_le_self H h)
  have b := (power_basis r hp (radius hp (restrict_action hp t hh)).andE₁).andE₁
  exact subModLattice_trans hp b.andE₁ b.andE₂ d
    (product_depth r hp w (restrict_commutes _ _ _ _ _) a)

theorem restrict_shift (hp : Γ ⊢[PRAAx] prime p)
    (t : Γ ⊢[PRAAx] action p U m H) (hh : Γ ⊢[PRAAx] le h H)
    (s : Γ ⊢[PRAAx] shift p (δ (restrict U m p H h) m) m Y r)
    (c : Γ ⊢[PRAAx] commutes Y (δ U m) m)
    (v : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (pred p*pw p h)*value p (determinant Y m)) (ZT.ofNat (m*r))) :
    Γ ⊢[PRAAx] shift p (δ U m) m Y (stride p H h*r) := by
  refine shift_of_value hp t s.andE₁ c (restrict_depth hp t hh s.andE₂.andE₂.andE₁) (ZT.derive ?_)
  have b := ZT.toZ_eq v
  simp only [ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_mul,map_mul] at b ⊢
  rw [natEq (stride_eq p hh)]
  simp only [Q.mk_mul,map_mul]
  linear_combination Groth.ι (Q.mk Γ (stride p H h))*b

theorem restricted_node_commutes (U m p H h i : PTm n) :
    Γ ⊢[PRAAx] commutes (gridNode (restrict U m p H h) m p i) (δ U m) m :=
  commute_sub (commute_difference (flip (commute_power _ (commute_power _ (matEq_refl _ _ _)))))
    (flip (commute_id _ _))

theorem restricted_node (i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (t : Γ ⊢[PRAAx] action p U m H) (hh : Γ ⊢[PRAAx] le h H) :
    Γ ⊢[PRAAx] shift p (δ U m) m (gridNode (restrict U m p H h) m p i) (stride p H h*one) := by
  have a := restrict_action hp t hh
  refine restrict_shift hp t hh (node_shift i hp a) (restricted_node_commutes _ _ _ _ _ _) ?_
  ipra_rw [Common.mul_one_right] using [ZT.subst_eq,ZT.subst_ofNat]
  exact (grid_radius i hp a.andE₂.andE₁ a.andE₂.andE₂).andE₂

theorem restricted_gap (i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (t : Γ ⊢[PRAAx] action p U m H) (hh : Γ ⊢[PRAAx] le h H)
    (hk : Γ ⊢[PRAAx] le one k) (small : Γ ⊢[PRAAx] lt k (pw p h)) :
    Γ ⊢[PRAAx] shift p (δ U m) m (gap (restrict U m p H h) m p i k)
      (stride p H h*(p*part p k)) := by
  have a := restrict_action hp t hh
  exact restrict_shift hp t hh (gap_shift i hp a hk small)
    (commute_sub (restricted_node_commutes _ _ _ _ _ _) (restricted_node_commutes _ _ _ _ _ _))
    (grid_distance i hp a.andE₂.andE₁ a.andE₂.andE₂ hk small).andE₂

#print axioms product_depth
#print axioms restrict_action
#print axioms restricted_node
#print axioms restricted_gap

end LeanProofs.IPRA.Analysis.RationalCyclotomicLattice
