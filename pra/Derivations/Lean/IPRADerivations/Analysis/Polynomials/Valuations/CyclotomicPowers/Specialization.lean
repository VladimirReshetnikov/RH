import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicPowers.Transfer
import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicAverage.OldPoint

/-!
# One cyclotomic root serving a family of powers

Each row k specifies a polynomial Xₖ, target Tₖ and exponent
1≤jₖ≤M. Starting from integral points of valuation at least r/L,
one computed p-power root Z permits simultaneous substitution of
Z^jₖ−I. Individual valuations and their sum increase by at most
1/C. The order bound depends only on p, M, L, C and a bound B on
the sum of the targets, independently of the polynomial degrees.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicPowers

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open CyclotomicAverage (targets subst_targets target_at level level_spec root root_period radius_le
  old targets_of_old)
open CyclotomicMatrix (subst_gauss)
open PrimePowerGauss (denom limit subst_limit)
open RationalCyclicAction (power)
open RationalCyclotomicLattice (action generator generator_action)
open RationalMatrixAlgebra (matEq identityMat)
open RationalMatrixHorner (subst_integral)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {X T J A : PTm 2} {p U m H h N z K r L M C B : PTm n}

def start (M L : PTm n) := M+L+L*M
ipra_subst start

def bound (p M L C B : PTm n) := limit (start M L) (p*(pw p M*C)) B
ipra_subst bound [subst_limit,subst_start]

def height (X : PTm 2) (p U m H N z K M L C B : PTm n) :=
  level X p U m H N z K (pw p M*C) (start M L) B
ipra_subst height [CyclotomicAverage.subst_level,subst_start]

def pick (X T J : PTm 2) (p U m H N z K M L C B : PTm n) :=
  let h := height X p U m H N z K M L C B
  root p U m H h (select X T J p U m H h N z K M)
ipra_subst pick [CyclotomicAverage.subst_root,subst_height,subst_select]

theorem start_ge (M L : PTm n) : Γ ⊢[PRAAx] le L (start M L) := by
  unfold start
  ipra_le sl (zero_le M) + sl (zero_le (L*M))

theorem bound_pos (p M C B : PTm n) (hL : Γ ⊢[PRAAx] le one L) :
    Γ ⊢[PRAAx] le one (bound p M L C B) :=
  Common.one_le_mul _ _ (le_trans hL (start_ge _ _)) (pw_one_le Common.one_le_two _)

private theorem lower_slope (M : PTm n) (hL : Γ ⊢[PRAAx] le one L)
    (t : Γ ⊢[PRAAx] targets X T p U m H N z K r L) :
    Γ ⊢[PRAAx] targets X T p U m H N z K r (start M L) := by
  have a := start_ge M L (Γ := Γ)
  unfold targets
  ipra_enter [hk] with [t,hL,a] using [subst_targets,subst_start,subst_integral,subst_gauss,
    subst_valLE,subst_inst2]
  have e := target_at t hk
  exact .andI e.andE₁ (valLE_trans (gaussVal_mono_slope _ _ _ _ _ _ _ (le_trans hL a) hL
    (mul_le_mul_left _ a)) e.andE₂)

def result (X T J : PTm 2) (p U m H N z K M r L C B : PTm n) :=
  let Z := pick X T J p U m H N z K M L C B
  let h := height X p U m H N z K M L C B
  le (start M L) h ⋏ lt h (bound p M L C B) ⋏
    matEq (power Z m (pw p (bound p M L C B))) (identityMat m) m m ⋏
    valLE (valFin one (denom p h)) (valFin r (L*M)) ⋏ each X T J p U m H N z K Z C ⋏
    valLE (newSum X J p U m H N z K Z) (valAdd (valSum T K z) (valFin one C))
ipra_subst result [subst_pick,subst_height,subst_start,subst_bound,RationalMatrixAlgebra.subst_matEq,
  RationalCyclicAction.subst_power,RationalMatrixAlgebra.subst_identityMat,subst_valLE,subst_valFin,
  PrimePowerGauss.subst_denom,subst_each,subst_newSum,subst_valAdd,subst_valSum]

theorem specialize (hp : Γ ⊢[PRAAx] prime p) (s : Γ ⊢[PRAAx] action p U m H)
    (hN : Γ ⊢[PRAAx] le one N) (hM : Γ ⊢[PRAAx] le one M) (hC : Γ ⊢[PRAAx] le two C)
    (hr : Γ ⊢[PRAAx] le one r) (hL : Γ ⊢[PRAAx] le one L)
    (large : Γ ⊢[PRAAx] le (bound p M L C B) H)
    (t : Γ ⊢[PRAAx] targets X T p U m H N z K r L)
    (u : Γ ⊢[PRAAx] powers J z K M)
    (cap : Γ ⊢[PRAAx] valLE (valSum T K z) (valFin B one)) :
    Γ ⊢[PRAAx] result X T J p U m H N z K M r L C B := by
  let h := height X p U m H N z K M L C B
  have c := le_trans Common.one_le_two hC
  have d := Common.one_le_mul _ _ (pw_one_le (le_trans Common.one_le_two hp.andE₁) M) c
  have a := level_spec hp hN d hr (le_trans hL (start_ge M L)) (lower_slope M hL t) cap
  have lo : Γ ⊢[PRAAx] le (M+L) h := le_trans (le_add_right _ _) a.andE₁
  have far : Γ ⊢[PRAAx] le (L*M) h := by
    refine le_trans ?_ a.andE₁
    unfold start
    ipra_le sl (zero_le (M+L))
  have hi := le_of_lt (lt_of_lt_of_le a.andE₂.andE₁ large)
  have fin := valIsFin_of_valLE_fin cap (valFin_isFin _ _)
  have col := common_column hp s hN hr hL lo hi t u fin c a.andE₂.andE₂
  exact .andI a.andE₁ (.andI a.andE₂.andE₁ (.andI (root_period _ hp s a.andE₂.andE₁ large)
    (.andI (radius_le hp hr (Common.one_le_mul _ _ hL hM) far)
      (transfer hp s hN hC (le_trans (le_add_right _ _) lo) hi t u fin col.andE₂))))

theorem move_points (hp : Γ ⊢[PRAAx] prime p)
    (hN : Γ ⊢[PRAAx] le one N) (hM : Γ ⊢[PRAAx] le one M) (hC : Γ ⊢[PRAAx] le two C)
    (hr : Γ ⊢[PRAAx] le one r) (hL : Γ ⊢[PRAAx] le one L)
    (large : Γ ⊢[PRAAx] le (bound p M L C B) H) (dim : Γ ⊢[PRAAx] m ≐ denom p H)
    (t : Γ ⊢[PRAAx] old X A T p (generator p m H) m H N z K r L)
    (u : Γ ⊢[PRAAx] powers J z K M)
    (cap : Γ ⊢[PRAAx] valLE (valSum T K z) (valFin B one)) :
    Γ ⊢[PRAAx] result X T J p (generator p m H) m H N z K M r L C B := by
  have s := generator_action hp dim (le_trans (bound_pos _ _ _ _ hL) large)
  exact specialize hp s hN hM hC hr hL large (targets_of_old hp s hN hL t) u cap

#print axioms start_ge
#print axioms bound_pos
#print axioms specialize
#print axioms move_points

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicPowers
