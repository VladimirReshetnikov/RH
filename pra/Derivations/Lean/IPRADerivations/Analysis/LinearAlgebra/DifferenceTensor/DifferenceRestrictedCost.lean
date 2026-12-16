import IPRADerivations.Analysis.LinearAlgebra.DifferenceTensor.DifferenceSaturation

/-! # The exact local cost of testing a line kernel

Over all integral matrices with zero line sums, of any width, the
largest cost after applying a linear map is attained on the short
difference basis itself. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.Analysis.SpreadRamifiedTrace

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalMatrixAlgebra
open RationalLocalClearing (clearCost subst_clearCost cost_product cost_integral_right)
open RationalLocalOptimalCarry (clearCost_congr_matEq)
open SpreadTensorMatrix (rational subst_rational rational_integral)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def restrictMap (F N c z f : PTm n) :=
  matMul F (rational c z f) N (c*pw (succ z) f) (c*pw z f)

def costBoundAt (p F N c z f a k : PTm n) :=
  let m := Syn.shift c * pw (succ (Syn.shift z)) (Syn.shift f)
  Fm.all (kernel (Syn.shift c) (Syn.shift z) (Syn.shift f) (var 0) (Syn.shift k) ⟶
    integralRect (Syn.shift p) (var 0) m (Syn.shift k) ⟶
    le (clearCost (Syn.shift p) (matMul (Syn.shift F) (var 0) (Syn.shift N) m (Syn.shift k))
      (Syn.shift N) (Syn.shift k)) (Syn.shift a))

def costBound (p F N c z f a : PTm n) :=
  Fm.all (costBoundAt (Syn.shift p) (Syn.shift F) (Syn.shift N) (Syn.shift c)
    (Syn.shift z) (Syn.shift f) (Syn.shift a) (var 0))

ipra_subst restrictMap
ipra_subst costBoundAt [Syn.shift_subst,Syn.subst_shift]
ipra_subst costBound [Syn.shift_subst,Syn.subst_shift]

theorem basis_kernel (c z f : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z) :
    Γ ⊢[PRAAx] kernel c z f (rational c z f) (c*pw z f) :=
  image_in_kernel c z f _ _ _ hc hz (matMul_id_right _ _ _)

theorem tested (F N c z f Y k : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z)
    (h : Γ ⊢[PRAAx] kernel c z f Y k) :
    Γ ⊢[PRAAx] matEq (matMul (restrictMap F N c z f) (solve c z f Y k) N (c*pw z f) k)
      (matMul F Y N (c*pw (succ z) f) k) N k :=
  matEq_trans (matMul_assoc F _ _ N _ _ k)
    (matMul_congr_right F N _ k ((kernel_iff_solved c z f Y k hc hz).andE₁.impE h))

theorem restricted_cost (p F N c z f Y k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z)
    (h : Γ ⊢[PRAAx] kernel c z f Y k) :
    let m := c*pw (succ z) f
    Γ ⊢[PRAAx] le (clearCost p (matMul F Y N m k) N k)
      (clearCost p (restrictMap F N c z f) N (c*pw z f) + clearCost p Y m k) := by
  intro m
  ipra_rw [← solve_cost p c z f Y k hp hc hz h]
  exact le_congr (clearCost_congr_matEq p _ _ N k hp (tested F N c z f Y k hc hz h))
    (.eqRefl _) (cost_product p _ _ N _ k hp)

theorem maximum (p F N c z f : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z) :
    Γ ⊢[PRAAx] costBound p F N c z f (clearCost p (restrictMap F N c z f) N (c*pw z f)) := by
  unfold costBound costBoundAt
  ipra_enter [h,int] with [hp,hc,hz] using
    [subst_prime,subst_kernel,subst_integralRect,subst_matMul,subst_clearCost,subst_restrictMap]
  ipra_scope [k,Y] sh Δ shifting [p,F,N,c,z,f]
  exact le_congr (clearCost_congr_matEq p' _ _ N' k hp (tested F' N' c' z' f' Y k hc hz h))
    (.eqRefl _) (cost_integral_right p' _ _ N' _ k hp (solve_integral p' c' z' f' Y k hp int))

theorem least_bound (p F N c z f a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z)
    (bound : Γ ⊢[PRAAx] costBound p F N c z f a) :
    Γ ⊢[PRAAx] le (clearCost p (restrictMap F N c z f) N (c*pw z f)) a := by
  let k := c*pw z f
  have b : Γ ⊢[PRAAx] costBoundAt p F N c z f a k := by
    ipra_elim bound at k using [costBound,subst_costBoundAt]
  have h := basis_kernel c z f hc hz
  have int := rational_integral p c z f hp
  unfold restrictMap
  ipra_elim b at (rational c z f) with [h,int] using
    [costBoundAt,k,pw,subst_kernel,subst_integralRect,subst_matMul,subst_clearCost]

#print axioms restricted_cost
#print axioms maximum
#print axioms least_bound

end LeanProofs.IPRA.Analysis.SpreadRamifiedTrace
