import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticePowerDistance
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicPowerReduction
import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicMultivariate.Uniform
import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicPowers.PowerRadius

/-!
# Passing a simultaneous bound to a list of generators

Each record of G is (A,i,a) with A integral and Aᵃ = Zᵢ. The
valuation of Aʲ−I is then at most that of Zᵢʲ−I. The same list
works for all j ≤ M, and repeated indices are allowed. Thus the
size bound may count both an index and its conjugate.
-/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMultivariate

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open CyclotomicPowers (argument subst_argument power_radius)
open PrimePowerGauss (denom subst_denom)
open RationalCyclicAction (power subst_power power_of_matEq power_exchange power_integral)
open RationalCyclotomicLattice (action subst_action valid_of_action localValue subst_localValue)
open RationalLatticeDivisibility (power_distance)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p U m H s s₀ M r L C B R G W w j A i a : PTm n}

theorem generator_le (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] action p U m H)
    (dim : Γ ⊢[PRAAx] m ≐ denom p H) (hL : Γ ⊢[PRAAx] le one L)
    (hr : Γ ⊢[PRAAx] le r L) (z : Γ ⊢[PRAAx] uniformRoots p U m H s s₀ M r L C B R)
    (hj : Γ ⊢[PRAAx] le one j) (b : Γ ⊢[PRAAx] le j M)
    (x : Γ ⊢[PRAAx] integralRect p A m m) (hi : Γ ⊢[PRAAx] lt i s)
    (e : Γ ⊢[PRAAx] matEq (rootAt p U m H R s i) (power A m a) m m) :
    Γ ⊢[PRAAx] valLE (localValue p U m H (argument A m j)) (valFin r L) := by
  have y := matEq_trans (power_of_matEq j e) (power_exchange _ _ _ _)
  have f := power_radius hp u dim hj b hL hr (uniformRoots_at z hi).andE₂
  exact valLE_trans (power_distance (valid_of_action hp u) (power_integral _ _ _ _ hp x)
    (power_integral _ _ _ _ hp (power_integral _ _ _ _ hp (power_integral _ _ _ _ hp u.andE₁))) y) f

def generates (p U m H s R g : PTm n) :=
  let A := fstT g
  let i := fstT (sndT g)
  let a := sndT (sndT g)
  integralRect p A m m ⋏ lt i s ⋏ matEq (rootAt p U m H R s i) (power A m a) m m
ipra_subst generates [subst_integralRect,subst_matEq,subst_rootAt,subst_power]

def generators (p U m H s R G W : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift W) ⟶
    generates (Syn.shift p) (Syn.shift U) (Syn.shift m) (Syn.shift H) (Syn.shift s)
      (Syn.shift R) (entry (Syn.shift G) (var 0)))
ipra_subst generators [subst_generates,subst_entry,Syn.subst_shift,Syn.shift_subst]

theorem generators_at (g : Γ ⊢[PRAAx] generators p U m H s R G W) (hw : Γ ⊢[PRAAx] lt w W) :
    Γ ⊢[PRAAx] generates p U m H s R (entry G w) := by
  ipra_elim g at w with [hw] using [generators,subst_generates,subst_entry]

def distances : PTm 2 :=
  let x := fstT (var (n := 2) 1)
  let y := sndT (var (n := 2) 1)
  let m := fstT (sndT x)
  let A := fstT (entry (fstT y) (var 0))
  localValue (fstT (fstT x)) (sndT (fstT x)) m (sndT (sndT x)) (argument A m (sndT y))

def inputs (p U m H G j : PTm n) := pairT (pairT (pairT p U) (pairT m H)) (pairT G j)
ipra_subst inputs

theorem distances_at (p U m H G j w : PTm n) :
    Γ ⊢[PRAAx] inst2 distances w (inputs p U m H G j) ≐
      localValue p U m H (argument (fstT (entry G w)) m j) := by
  ipra_eval [distances,inputs,subst_localValue,subst_argument,subst_entry]

def distanceSum (p U m H G W j : PTm n) := valSum distances W (inputs p U m H G j)
ipra_subst distanceSum [subst_valSum,subst_inputs]

theorem sum_le (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] action p U m H)
    (dim : Γ ⊢[PRAAx] m ≐ denom p H) (hL : Γ ⊢[PRAAx] le one L)
    (hr : Γ ⊢[PRAAx] le r L) (z : Γ ⊢[PRAAx] uniformRoots p U m H s s₀ M r L C B R)
    (hj : Γ ⊢[PRAAx] le one j) (b : Γ ⊢[PRAAx] le j M)
    (g : Γ ⊢[PRAAx] generators p U m H s R G W) (hW : Γ ⊢[PRAAx] le W s₀) :
    Γ ⊢[PRAAx] valLE (distanceSum p U m H G W j) (valFin (s₀*r) L) := by
  let v := valFin r L
  have q := valSum_const (Γ := Γ) (var 1) W v v (by
    ipra_enter [hw] using [subst_valEq,subst_inst2]
    exact valEq_refl _)
  refine valLE_trans (valSum_mono _ (var 1) _ _ v ?_)
    (valLE_trans q.andE₁ (valLE_trans (valNatMul_le_of_le_nat _ hW) (valNatMul_valFin _ _ hL).andE₁))
  dsimp only [v]
  ipra_enter [hw] with [hp,u,dim,hL,hr,z,hj,b,g] using [subst_prime,subst_action,subst_denom,
    subst_uniformRoots,subst_generators,subst_valLE,subst_inst2,subst_inputs,subst_valFin]
  have e := generators_at g hw
  exact valLE_trans (valEq_of_eq (distances_at _ _ _ _ _ _ _)).andE₁
    (generator_le hp u dim hL hr z hj b e.andE₁ e.andE₂.andE₁ e.andE₂.andE₂)

#print axioms generator_le
#print axioms generators_at
#print axioms distances_at
#print axioms sum_le

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMultivariate
