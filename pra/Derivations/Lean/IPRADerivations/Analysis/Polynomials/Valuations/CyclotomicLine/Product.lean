import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeGaugeList
import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicAverage.Specialization
import IPRADerivations.Analysis.Polynomials.Horner.MatrixTables.Commutation

/-!
# Products on a cyclotomic line

The rows of X are univariate matrix polynomials. Evaluate every
row at Y and multiply the results in order, with later rows on
the left. At a cyclotomic node Y=Z−I their sum of valuations is
the actual valuation of this ordered product.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicLine

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open CyclotomicAverage (node subst_node value_int args subst_args evaluations evaluations_at newSum
  targets subst_targets target_at)
open PrimePowerGauss (denom subst_denom)
open RationalCyclicAction (commutes subst_commutes difference subst_difference)
open RationalCyclotomicLattice (action subst_action localValue restricted_node_commutes
  valid_of_action difference_lattice difference_valuation)
open RationalLatticeDivisibility (gauge_matProd valuedFactors subst_gauge)
open RationalLiftChainExchange (matProd subst_matProd)
open RationalMatrixAlgebra
open RationalMatrixHorner (point subst_point central subst_central point_commutes)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X T : PTm 2} {p U m H h N z K k i r L : PTm n}

private def data (m N z Y : PTm n) := pairT (pairT m N) (pairT z Y)
ipra_subst data

private def size : PTm 1 := fstT (fstT (var 0))

private def row (X : PTm 2) (i z : PTm n) := inst2 X i z
ipra_subst row [subst_inst2]

private def factors (X : PTm 2) : PTm 2 :=
  let a := fstT (var (n := 2) 1)
  let b := sndT (var (n := 2) 1)
  point (fstT a) (sndT a) (row X (var 0) (fstT b)) (sndT b) (sndT a)

private theorem size_at (m N z Y : PTm n) :
    Γ ⊢[PRAAx] RationalLiftChainExchange.inst1 size (data m N z Y) ≐ m := by
  ipra_eval [RationalLiftChainExchange.inst1,size,data]

private theorem factors_at (X : PTm 2) (m N z Y k : PTm n) :
    Γ ⊢[PRAAx] inst2 (factors X) k (data m N z Y) ≐ point m N (inst2 X k z) Y N := by
  ipra_eval [factors,data,subst_point,subst_row]

def product (X : PTm 2) (m N z K Y : PTm n) :=
  matProd (factors X) size K (data m N z Y)
ipra_subst product [subst_matProd,subst_data]

theorem product_zero (X : PTm 2) (m N z Y : PTm n) :
    Γ ⊢[PRAAx] product X m N z zero Y ≐ identityMat m := by
  unfold product
  ipra_rw [RationalLiftChainExchange.matProd_zero,size_at] using [subst_identityMat]

theorem product_succ (X : PTm 2) (m N z K Y : PTm n) :
    Γ ⊢[PRAAx] product X m N z (succ K) Y ≐
      matMul (point m N (inst2 X K z) Y N) (product X m N z K Y) m m m := by
  unfold product
  ipra_rw [RationalLiftChainExchange.matProd_succ,size_at,factors_at] using [subst_matMul]

def centralRows (X : PTm 2) (m N z K W : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift K) ⟶ central (Syn.shift m) (Syn.shift N)
    (inst2 X (var 0) (Syn.shift z)) (Syn.shift W))
ipra_subst centralRows [subst_central,subst_inst2,Syn.subst_shift,Syn.shift_subst]

theorem centralRows_at {W : PTm n} (c : Γ ⊢[PRAAx] centralRows X m N z K W)
    (hk : Γ ⊢[PRAAx] lt k K) : Γ ⊢[PRAAx] central m N (inst2 X k z) W := by
  ipra_elim c at k with [hk] using [centralRows,subst_central,subst_inst2]

private theorem measured (i : PTm n) (hp : Γ ⊢[PRAAx] prime p) (a : Γ ⊢[PRAAx] action p U m H)
    (hi : Γ ⊢[PRAAx] le h H) (hN : Γ ⊢[PRAAx] le one N)
    (t : Γ ⊢[PRAAx] targets X T p U m H N z K r L)
    (c : Γ ⊢[PRAAx] centralRows X m N z K (difference U m)) :
    Γ ⊢[PRAAx] valuedFactors (factors X) (evaluations X) p (difference U m) m (denom p H)
      (data m N z (node p U m H h i)) (pairT i (args p U m H h N z)) K := by
  unfold valuedFactors
  ipra_enter [hk] with [hp,a,hi,hN,t,c] using [subst_prime,subst_action,subst_targets,subst_centralRows,
    subst_integralRect,subst_inst2,subst_data,subst_node,subst_commutes,subst_difference,subst_valEq,
    subst_gauge,subst_denom,subst_args]
  ipra_rw [factors_at,evaluations_at] using [subst_integralRect,subst_commutes,subst_valEq,subst_gauge]
  exact .andI (value_int _ (.andI hp (.andI a (.andI hi (.andI hN (target_at t hk).andE₁)))))
    (.andI (point_commutes _ hN (centralRows_at c hk) (restricted_node_commutes _ _ _ _ _ _))
      (valEq_refl _))

theorem product_value (i : PTm n) (hp : Γ ⊢[PRAAx] prime p) (a : Γ ⊢[PRAAx] action p U m H)
    (dim : Γ ⊢[PRAAx] m ≐ denom p H) (hi : Γ ⊢[PRAAx] le h H) (hN : Γ ⊢[PRAAx] le one N)
    (t : Γ ⊢[PRAAx] targets X T p U m H N z K r L)
    (c : Γ ⊢[PRAAx] centralRows X m N z K (difference U m)) :
    let P := product X m N z K (node p U m H h i)
    Γ ⊢[PRAAx] integralRect p P m m ⋏ commutes P (difference U m) m ⋏
      valEq (localValue p U m H P) (newSum X p U m H h N z K i) :=
  gauge_matProd (valid_of_action hp a) (difference_lattice hp a) (difference_valuation hp a dim)
    (le_congr (.eqRefl one) dim.eqSymm (valid_of_action hp a).andE₂.andE₁)
    (size_at _ _ _ _) (measured i hp a hi hN t c)

#print axioms product_zero
#print axioms product_succ
#print axioms centralRows_at
#print axioms product_value

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicLine
