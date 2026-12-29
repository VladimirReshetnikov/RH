import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrecisionCongruence
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTensorValuation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixSlices

/-! # Congruence of rectangular matrices by square blocks

Every entry belongs to the block indexed by its row and column
quotients. The remainders give its position in the block. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.Table (subst_cell)
open RationalBlockSchur (blk blk_at subst_blk blk_matSub)
open RationalDivision (rationalEq_of_eq)
open RationalKroneckerProduct (kron_quo_lt lt_factor_right)
open RationalLocalDefect (integralRect_subMat)
open RationalMatrixAlgebra (integralRect cell_congr matEq_symm)
open RationalMatrixTraceAndProjectors (subst_matSub)
open RationalPrimeSumFloor (floor_of_equal subst_atLeast)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k A B m t h r c : PTm n}

theorem integralRect_blk (ha : Γ ⊢[PRAAx] integralRect p A (m*h) (t*h))
    (hr : Γ ⊢[PRAAx] lt r m) (hc : Γ ⊢[PRAAx] lt c t) :
    Γ ⊢[PRAAx] integralRect p (blk A r c h) h h :=
  integralRect_subMat p A (r*h) (c*h) h h (m*h) (t*h)
    (Order.mul_add_le_mul_of_lt hr) (Order.mul_add_le_mul_of_lt hc) ha

def blocksAtRow (p k A B t h r : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift t) ⟶
    modAt (Syn.shift p) (Syn.shift k)
      (blk (Syn.shift A) (Syn.shift r) (var 0) (Syn.shift h))
      (blk (Syn.shift B) (Syn.shift r) (var 0) (Syn.shift h)) (Syn.shift h) (Syn.shift h))

def blocksAt (p k A B m t h : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ blocksAtRow (Syn.shift p) (Syn.shift k)
    (Syn.shift A) (Syn.shift B) (Syn.shift t) (Syn.shift h) (var 0))

ipra_subst blocksAtRow [subst_modAt,subst_blk]
ipra_subst blocksAt [subst_blocksAtRow]

theorem blocksAt_at (obs : Γ ⊢[PRAAx] blocksAt p k A B m t h)
    (hr : Γ ⊢[PRAAx] lt r m) (hc : Γ ⊢[PRAAx] lt c t) :
    Γ ⊢[PRAAx] modAt p k (blk A r c h) (blk B r c h) h h := by
  ipra_elim obs at r with [hr] using [blocksAt,subst_blocksAtRow]
    at c with [hc] using [blocksAtRow,subst_modAt,subst_blk]

theorem blocksAt_of_modAt (hp : Γ ⊢[PRAAx] prime p)
    (ab : Γ ⊢[PRAAx] modAt p k A B (m*h) (t*h)) :
    Γ ⊢[PRAAx] blocksAt p k A B m t h := by
  unfold blocksAt blocksAtRow
  ipra_enter [hr,hc] with [hp,ab] using [subst_prime,subst_modAt,subst_blk]
  exact of_equal hp (matEq_symm (blk_matSub _ _ _ _ _ _ _ hr hc)) (block_bound hp ab hr hc)

theorem of_blocksAt (hp : Γ ⊢[PRAAx] prime p)
    (obs : Γ ⊢[PRAAx] blocksAt p k A B m t h) :
    Γ ⊢[PRAAx] modAt p k A B (m*h) (t*h) := by
  unfold modAt bound boundRow
  ipra_enter [hi,hj] with [hp,obs] using [subst_prime,subst_blocksAt,subst_matSub,
    subst_cell,subst_atLeast]
  ipra_scope [i,j] _ _ shifting [A,B,h]
  have hr := kron_quo_lt hi
  have hc := kron_quo_lt hj
  have part := of_equal hp (blk_matSub A' B' _ _ h' _ _ hr hc) (blocksAt_at obs hr hc)
  have di := div_mod_at (x := i) (lt_factor_right hi)
  have dj := div_mod_at (x := j) (lt_factor_right hj)
  have ri := di.andE₁.eqTrans (congrAdd (mul_comm _ _) (.eqRefl _))
  have cj := dj.andE₁.eqTrans (congrAdd (mul_comm _ _) (.eqRefl _))
  refine floor_of_equal _ _ _ _ hp ?_ (cell_bound part di.andE₂ dj.andE₂)
  exact rationalEq_of_eq ((cell_congr (.eqRefl _) ri cj).eqTrans
    (blk_at _ _ _ _ _ _ di.andE₂ dj.andE₂).eqSymm)

#print axioms integralRect_blk
#print axioms subst_blocksAt
#print axioms blocksAt_at
#print axioms blocksAt_of_modAt
#print axioms of_blocksAt

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
