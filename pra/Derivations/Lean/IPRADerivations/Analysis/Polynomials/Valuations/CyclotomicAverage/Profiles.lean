import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicAverage.Iteration
import IPRADerivations.Analysis.Polynomials.Valuations.TropicalProduct.Level

/-!
# Applying a common level to matrix polynomials

A family consists of parameterized coefficient sequences X(i,z)
and target values T(i,z). A target may be any upper bound on the
corresponding initial Gauss value. The common level search uses the
sum of these targets.
-/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicAverage

open_ipra
open CyclotomicMatrix (coefficients gauss subst_gauss last data subst_data)
open private CyclotomicMatrix.compare_gauss from
  IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicMatrixSpecialization
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open PrimePowerGauss (denom subst_denom limit)
open RationalCyclotomicLattice (action subst_action)
open RationalMatrixHorner (input integral subst_integral)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {X T : PTm 2} {p U m H h N z K r L C B i : PTm n}

def targets (X T : PTm 2) (p U m H N z K r L : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift K) ⟶
    integral input (Syn.shift p) (Syn.shift m) (Syn.shift N) (inst2 X (var 0) (Syn.shift z)) ⋏
    valLE (gauss input (Syn.shift p) (Syn.shift U) (Syn.shift m) (Syn.shift H)
      (inst2 X (var 0) (Syn.shift z)) (Syn.shift N) (Syn.shift r) (Syn.shift L))
      (inst2 T (var 0) (Syn.shift z)))
ipra_subst targets [subst_integral,subst_valLE,subst_gauss,subst_inst2,Syn.subst_shift,Syn.shift_subst]

theorem target_at (t : Γ ⊢[PRAAx] targets X T p U m H N z K r L) (hi : Γ ⊢[PRAAx] lt i K) :
    Γ ⊢[PRAAx] integral input p m N (inst2 X i z) ⋏
      valLE (gauss input p U m H (inst2 X i z) N r L) (inst2 T i z) := by
  ipra_specialize t at i as a with [hi] using [targets,subst_integral,subst_valLE,subst_gauss,subst_inst2]
  exact a

private def lookup (X : PTm 2) (i z : PTm n) := inst2 X i z
ipra_subst lookup [subst_inst2]

def addresses (X : PTm 2) : PTm 2 :=
  let a := var (n := 2) 1
  data (fstT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) (fstT (sndT (sndT a)))
    (lookup X (var 0) (sndT (sndT (sndT a))))

theorem addresses_at (X : PTm 2) (p U m H z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (addresses X) i (data p U m H z) ≐ data p U m H (inst2 X i z) := by
  ipra_eval [addresses,data,subst_data,subst_lookup]

def degree (X : PTm 2) (p U m H h N z K : PTm n) :=
  TropicalProduct.degree (coefficients input) (addresses X) N K (data p U m H z) one (denom p h)
ipra_subst degree [TropicalProduct.subst_degree,subst_denom,subst_data]

theorem degree_zero (X : PTm 2) (p U m H h N z : PTm n) :
    Γ ⊢[PRAAx] degree X p U m H h N z zero ≐ zero :=
  sum_zero _ _

theorem degree_succ (X : PTm 2) (p U m H h N z K : PTm n) :
    Γ ⊢[PRAAx] degree X p U m H h N z (succ K) ≐
      degree X p U m H h N z K + last input p U m H (inst2 X K z) N h := by
  refine (TropicalProduct.degree_succ _ _ _ _ _ _ _).eqTrans ?_
  ipra_rw [addresses_at] using [subst_gaussMaxIdx]

private theorem mass_le (t : Γ ⊢[PRAAx] targets X T p U m H N z K r L) :
    Γ ⊢[PRAAx] valLE (TropicalProduct.mass (coefficients input) (addresses X) N K (data p U m H z) r L)
      (valSum T K z) := by
  refine valSum_mono _ _ _ _ _ ?_
  ipra_enter [hi] with [t] using [subst_valLE,subst_inst2,TropicalProduct.subst_payload,subst_data,subst_targets]
  ipra_rw [TropicalProduct.values_at,addresses_at] using [subst_valLE,subst_gaussVal]
  exact (target_at t hi).andE₂

def level (X : PTm 2) (p U m H N z K C L B : PTm n) :=
  TropicalProduct.level (coefficients input) (addresses X) N K (data p U m H z) p (p*C) L B
ipra_subst level [TropicalProduct.subst_level,subst_data]

theorem level_spec (hp : Γ ⊢[PRAAx] prime p) (hN : Γ ⊢[PRAAx] le one N)
    (hC : Γ ⊢[PRAAx] le one C) (hr : Γ ⊢[PRAAx] le one r) (hL : Γ ⊢[PRAAx] le one L)
    (t : Γ ⊢[PRAAx] targets X T p U m H N z K r L)
    (cap : Γ ⊢[PRAAx] valLE (valSum T K z) (valFin B one)) :
    let h := level X p U m H N z K C L B
    Γ ⊢[PRAAx] le L h ⋏ lt h (limit L (p*C) B) ⋏
      lt (p*C*(h+two)*degree X p U m H h N z K) (denom p h) :=
  TropicalProduct.level_spec hp.andE₁ hN
    (Common.one_le_mul _ _ (le_trans Common.one_le_two hp.andE₁) hC) hr hL
    (valLE_trans (mass_le t) cap)

def ready (X T : PTm 2) (p U m H h N z K : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift K) ⟶
    valid (Syn.shift p) (Syn.shift U) (Syn.shift m) (Syn.shift H) (Syn.shift h) (Syn.shift N)
      (inst2 X (var 0) (Syn.shift z)) ⋏
    valLE (gauss input (Syn.shift p) (Syn.shift U) (Syn.shift m) (Syn.shift H)
      (inst2 X (var 0) (Syn.shift z)) (Syn.shift N) one (denom (Syn.shift p) (Syn.shift h)))
      (inst2 T (var 0) (Syn.shift z)))
ipra_subst ready [subst_valid,subst_valLE,subst_gauss,subst_denom,subst_inst2,Syn.subst_shift,Syn.shift_subst]

theorem ready_at (a : Γ ⊢[PRAAx] ready X T p U m H h N z K) (hi : Γ ⊢[PRAAx] lt i K) :
    Γ ⊢[PRAAx] valid p U m H h N (inst2 X i z) ⋏
      valLE (gauss input p U m H (inst2 X i z) N one (denom p h)) (inst2 T i z) := by
  ipra_specialize a at i as e with [hi] using
    [ready,subst_valid,subst_valLE,subst_gauss,subst_denom,subst_inst2]
  exact e

theorem ready_of_targets (hp : Γ ⊢[PRAAx] prime p) (s : Γ ⊢[PRAAx] action p U m H)
    (hN : Γ ⊢[PRAAx] le one N) (hr : Γ ⊢[PRAAx] le one r) (hL : Γ ⊢[PRAAx] le one L)
    (lo : Γ ⊢[PRAAx] le L h) (hi : Γ ⊢[PRAAx] le h H)
    (t : Γ ⊢[PRAAx] targets X T p U m H N z K r L) :
    Γ ⊢[PRAAx] ready X T p U m H h N z K := by
  unfold ready
  ipra_enter [hk] with [hp,s,hN,hr,hL,lo,hi,t] using [subst_valid,subst_valLE,subst_gauss,subst_denom,
    subst_inst2,subst_prime,subst_action,subst_targets]
  have a := target_at t hk
  exact .andI (.andI hp (.andI s (.andI hi (.andI hN a.andE₁))))
    (valLE_trans (CyclotomicMatrix.compare_gauss hp hr hL lo _ _ _ _ _ _) a.andE₂)

#print axioms level_spec
#print axioms ready_of_targets

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicAverage
