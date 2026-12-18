import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicAverage.Specialization
import IPRADerivations.Analysis.Polynomials.Horner.MatrixTables.Lattice

/-!
# Moving a family of old points to one cyclotomic point

The old point for each input polynomial can be different. It is
enough that it commutes with the filtration operator and has value
at least r/L. A bound on each old evaluation then supplies the
required Gauss bound for simultaneous specialization.
-/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicAverage

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open CyclotomicMatrix (gauss subst_gauss data subst_data coefficients coefficients_at)
open PrimePowerGauss (denom subst_denom limit)
open RationalCyclicAction (power exponent commutes subst_commutes difference subst_difference)
open RationalCyclotomicLattice (action subst_action localValue subst_localValue valid_of_action)
open RationalMatrixAlgebra
open RationalMatrixHorner (input input_at integral subst_integral point subst_point point_lower lower)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {X A T : PTm 2} {p U m H N z K r L C B x a : PTm n}

private theorem coefficients_lower (p U m H N x r : PTm n) (hL : Γ ⊢[PRAAx] le one L) :
    Γ ⊢[PRAAx] lower p (difference U m) m (denom p H) x N
      (gauss input p U m H x N r L) (valFin r L) := by
  unfold lower
  ipra_enter [hi] with [hL] using [subst_valLE,subst_valAdd,subst_gauss,subst_valNatMul,subst_valFin,
    RationalLatticeDivisibility.subst_gauge,subst_difference,subst_denom,
    LeanProofs.IPRA.Foundations.MasterCertificate.subst_entry]
  refine valLE_trans (gaussVal_le_weight _ _ _ _ hi) ?_
  unfold gaussWeight
  ipra_rw [coefficients_at,input_at] using [subst_valLE,subst_valAdd,subst_localValue]
  exact valAdd_mono (valLE_refl _) (valNatMul_valFin _ _ hL).andE₂

def admissible (p U m H r L a : PTm n) :=
  integralRect p a m m ⋏ commutes a (difference U m) m ⋏
    valLE (valFin r L) (localValue p U m H a)
ipra_subst admissible [subst_integralRect,subst_commutes,subst_difference,subst_valLE,subst_valFin,subst_localValue]

theorem gauss_le_point (hp : Γ ⊢[PRAAx] prime p) (s : Γ ⊢[PRAAx] action p U m H)
    (hN : Γ ⊢[PRAAx] le one N) (hL : Γ ⊢[PRAAx] le one L)
    (hx : Γ ⊢[PRAAx] integral input p m N x) (ha : Γ ⊢[PRAAx] admissible p U m H r L a) :
    Γ ⊢[PRAAx] valLE (gauss input p U m H x N r L)
      (localValue p U m H (point m N x a N)) :=
  point_lower (valid_of_action hp s) hN ha.andE₂.andE₁ ha.andE₁ hx
    (coefficients_lower _ _ _ _ _ _ _ hL) ha.andE₂.andE₂

def old (X A T : PTm 2) (p U m H N z K r L : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift K) ⟶
    integral input (Syn.shift p) (Syn.shift m) (Syn.shift N) (inst2 X (var 0) (Syn.shift z)) ⋏
    admissible (Syn.shift p) (Syn.shift U) (Syn.shift m) (Syn.shift H) (Syn.shift r) (Syn.shift L)
      (inst2 A (var 0) (Syn.shift z)) ⋏
    valLE (localValue (Syn.shift p) (Syn.shift U) (Syn.shift m) (Syn.shift H)
      (point (Syn.shift m) (Syn.shift N) (inst2 X (var 0) (Syn.shift z))
        (inst2 A (var 0) (Syn.shift z)) (Syn.shift N))) (inst2 T (var 0) (Syn.shift z)))
ipra_subst old [subst_integral,subst_admissible,subst_valLE,subst_localValue,subst_point,subst_inst2,
  Syn.subst_shift,Syn.shift_subst]

theorem targets_of_old (hp : Γ ⊢[PRAAx] prime p) (s : Γ ⊢[PRAAx] action p U m H)
    (hN : Γ ⊢[PRAAx] le one N) (hL : Γ ⊢[PRAAx] le one L)
    (t : Γ ⊢[PRAAx] old X A T p U m H N z K r L) :
    Γ ⊢[PRAAx] targets X T p U m H N z K r L := by
  unfold targets
  ipra_enter [hi] with [hp,s,hN,hL] using
    [subst_prime,subst_action,subst_integral,subst_inst2,subst_valLE,subst_gauss]
  have q := t.allOpen.wk.impE hi
  exact .andI q.andE₁ (valLE_trans (gauss_le_point hp s hN hL q.andE₁ q.andE₂.andE₁) q.andE₂.andE₂)

theorem move_points (hp : Γ ⊢[PRAAx] prime p) (s : Γ ⊢[PRAAx] action p U m H)
    (hN : Γ ⊢[PRAAx] le one N) (hC : Γ ⊢[PRAAx] le two C)
    (hr : Γ ⊢[PRAAx] le one r) (hL : Γ ⊢[PRAAx] le one L)
    (large : Γ ⊢[PRAAx] le (limit L (p*C) B) H)
    (t : Γ ⊢[PRAAx] old X A T p U m H N z K r L)
    (cap : Γ ⊢[PRAAx] valLE (valSum T K z) (valFin B one)) :
    let h := level X p U m H N z K C L B
    let i := select X T p U m H h N z K
    Γ ⊢[PRAAx] le L h ⋏ lt h (limit L (p*C) B) ⋏ lt i (pw p h) ⋏
      lt (exponent p i) (pw p (succ h)) ⋏ val p (exponent p i) ≐ zero ⋏
      matEq (power (root p U m H h i) m (pw p (limit L (p*C) B))) (identityMat m) m m ⋏
      valLE (valFin one (denom p h)) (valFin r L) ⋏ each X T p U m H h N z K i C ⋏
      valLE (newSum X p U m H h N z K i) (valAdd (valSum T K z) (valFin one C)) :=
  specialize hp s hN hC hr hL large (targets_of_old hp s hN hL t) cap

#print axioms gauss_le_point
#print axioms targets_of_old
#print axioms move_points

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicAverage
