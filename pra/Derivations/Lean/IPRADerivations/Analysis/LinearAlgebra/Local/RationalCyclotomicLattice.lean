import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticePowers
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTorsionGrid

/-!
# The cyclotomic filtration on a stable lattice

For an integral action U satisfying Φ_{p^(h+1)}(U)=0, write W=I−U.
The row lattice of W^d equals p times the original lattice, where
d=(p−1)p^h. Frobenius mod p then gives divisibility of I−U^j by
W^(p^vₚ(j)) when vₚ(j) ≤ h. These are statements about all entries,
so they can be used for comparisons involving sums of matrices.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalCyclotomicLattice

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val cof_eq)
open RationalCyclicAction (power subst_power power_integral power_mul orbitSum orbit_integral
  commutes flip commute_sum commute_difference difference_integral prime_period orbit_zero_of_period)
open RationalLatticeDivisibility (basis depth depth_power depth_mono power_basis scalar scalar_basis
  scalar_multiple transfer left_mul of_difference)
open RationalLocalModuleLength (subModLattice subModLattice_trans)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub_congr_matEq)
open RationalMatrixValuation (prime_power_radius cyclotomic_divisible prime_frobenius
  frobenius_iterate reverse_difference geometric_difference)
open RationalPrimeValuation (nonzero value subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

local notation "δ" => RationalCyclicAction.difference

variable {n : ℕ} {Γ : List (Fm PTm n)} {U m p h a j V r : PTm n}

def action (p U m h : PTm n) :=
  integralRect p U m m ⋏ matEq (power U m (pw p (succ h))) (identityMat m) m m ⋏
    nonzero (determinant (δ (power U m (pw p h)) m) m)
ipra_subst action [subst_integralRect,subst_matEq,subst_power,subst_identityMat,
  subst_nonzero,subst_determinant,RationalCyclicAction.subst_difference]

theorem radius (hp : Γ ⊢[PRAAx] prime p) (t : Γ ⊢[PRAAx] action p U m h) :
    Γ ⊢[PRAAx] basis p (δ U m) m ⋏
      ZT.eq (ZT.ofNat (pred p*pw p h)*value p (determinant (δ U m) m)) (ZT.ofNat m) := by
  have a := prime_power_radius h hp t.andE₁
    (orbit_zero_of_period (prime_period h t.andE₂.andE₁) t.andE₂.andE₂)
  exact .andI (.andI (difference_integral _ _ _ hp t.andE₁) a.andE₁) a.andE₂

theorem prime_depth (hp : Γ ⊢[PRAAx] prime p) (t : Γ ⊢[PRAAx] action p U m h) :
    Γ ⊢[PRAAx] depth p (δ U m) m (scalar p m) (pred p*pw p h) := by
  have r := radius hp t
  have d := power_basis (pred p*pw p h) hp r.andE₁
  have s := scalar_basis m hp
  have g := cyclotomic_divisible h hp t.andE₁
    (orbit_zero_of_period (prime_period h t.andE₂.andE₁) t.andE₂.andE₂)
  refine RationalLatticeDivisibility.reverse hp d.andE₁ s.andE₁ (scalar_multiple hp g) (ZT.derive ?_)
  rw [ZT.toZ_eq d.andE₂,ZT.toZ_eq r.andE₂,ZT.toZ_eq s.andE₂]

theorem frobenius_depth (hp : Γ ⊢[PRAAx] prime p) (t : Γ ⊢[PRAAx] action p U m h)
    (ha : Γ ⊢[PRAAx] le a h) :
    Γ ⊢[PRAAx] depth p (δ U m) m (δ (power U m (pw p a)) m) (pw p a) := by
  have w := (radius hp t).andE₁
  have q := reverse_difference hp (frobenius_iterate a hp (prime_frobenius m hp) t.andE₁)
  have hp1 := le_trans Common.one_le_two hp.andE₁
  have pos := Order.le_of_lt_succ (a := one)
    (le_congr (.eqRefl two) (Common.pos_of_two_le hp.andE₁) hp.andE₁)
  have low : Γ ⊢[PRAAx] le (pw p a) (pred p*pw p h) := by
    ipra_le sl (pw_le_pw_exp hp1 ha) + 𝔞 (pw p h)*sl pos
  have s := (scalar_basis m hp).andE₁
  exact of_difference hp (subModLattice_trans hp s.andE₁ s.andE₂ (scalar_multiple hp q)
    (depth_mono hp w (prime_depth hp t) low)) (depth_power _ hp w)

theorem multiple (j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (v : Γ ⊢[PRAAx] integralRect p V m m) (b : Γ ⊢[PRAAx] depth p U m (δ V m) r) :
    Γ ⊢[PRAAx] depth p U m (δ (power V m j) m) r := by
  have c : Γ ⊢[PRAAx] commutes (δ V m) (orbitSum V m j) m :=
    commute_sum j (flip (commute_difference (matEq_refl _ _ _)))
  exact transfer hp (matEq_trans (matEq_symm (geometric_difference _ _ _)) c)
    (left_mul hp (orbit_integral _ _ _ _ hp v) b)

theorem shift_depth (hp : Γ ⊢[PRAAx] prime p) (t : Γ ⊢[PRAAx] action p U m h)
    (order : Γ ⊢[PRAAx] le (val p j) h) :
    Γ ⊢[PRAAx] depth p (δ U m) m (δ (power U m j) m) (pw p (val p j)) := by
  let c := quo j (pw p (val p j))
  have b := multiple c hp (power_integral _ _ _ _ hp t.andE₁) (frobenius_depth hp t order)
  have e := (cof_eq (m := j) hp.andE₁).eqTrans (mul_comm _ _)
  have s := power_mul (Γ := Γ) U m (pw p (val p j)) c
  unfold c at s
  ipra_rw [← e] at s using [subst_matEq,subst_power]
  exact transfer hp (matSub_congr_matEq (matEq_refl _ _ _) (matEq_symm s)) b

#print axioms prime_depth
#print axioms frobenius_depth
#print axioms shift_depth

end LeanProofs.IPRA.Analysis.RationalCyclotomicLattice
