import IPRADerivations.Core.LogicTactics
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceAndProjectors
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalPrimeSumFloor

/-! # Entrywise signed valuation bounds for rational matrices -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra

open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalRowSpan (columnData subst_columnData)
open RationalRowSpanGaussianEmbedding (columnBody column_body_at)
open RationalMatrixTraceAndProjectors (matSub matSub_at subst_matSub)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalDivision (rationalEq_of_eq)
open RationalMatrixAlgebra
open RationalPrimeSumFloor (atLeast subst_atLeast floor_of_equal)
open RationalPrimeValuationOrder

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B m k r i j p : PTm n} {s t : ZT n}

private theorem subst_lift {l : ℕ} (σ : Fin n → PTm l) (z : ZT n) :
    ZT.subst (Syn.up σ) ⟨Syn.shift z.pos,Syn.shift z.neg⟩ =
      ⟨Syn.shift (ZT.subst σ z).pos,Syn.shift (ZT.subst σ z).neg⟩ := by
  simp only [ZT.subst,RationalMatrixAlgebra.subst_up_shift]

private theorem inst_lift (i : PTm n) (z : ZT n) :
    ZT.subst (Syn.inst i) ⟨Syn.shift z.pos,Syn.shift z.neg⟩ = z := by
  simp only [ZT.subst,Syn.subst_inst_shift]

def boundRow (p A k i : PTm n) (s : ZT n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶ atLeast (Syn.shift p) ⟨Syn.shift s.pos,Syn.shift s.neg⟩
    (cell (Syn.shift A) (Syn.shift i) (var 0)))

def bound (p A m k : PTm n) (s : ZT n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ boundRow (Syn.shift p) (Syn.shift A) (Syn.shift k)
    (var 0) ⟨Syn.shift s.pos,Syn.shift s.neg⟩)

ipra_subst boundRow [subst_atLeast,subst_cell,RationalMatrixAlgebra.subst_up_shift,subst_lift]
ipra_subst bound [subst_boundRow,RationalMatrixAlgebra.subst_up_shift,subst_lift]

theorem cell_bound (a : Γ ⊢[PRAAx] bound p A m k s)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] atLeast p s (cell A i j) := by
  have row : Γ ⊢[PRAAx] boundRow p A k i s := by
    ipra_elim a at i with [hi] using [bound,subst_boundRow,inst_lift]
  ipra_elim row at j with [hj] using [boundRow,subst_atLeast,subst_cell,inst_lift]

theorem product_cell (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] bound p A m k s) (b : Γ ⊢[PRAAx] bound p B k r t)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] atLeast p (s+t) (cell (matMul A B m k r) i j) := by
  refine floor_of_equal _ _ _ _ hp (rationalEq_of_eq (matMul_cell _ _ _ _ _ _ _ hi hj))
    (RationalPrimeSumFloor.sum_floor columnBody p k (columnData B (entry A i) j) _ hp ?_)
  ipra_enter [hl] with [hp,a,b,hi,hj] using [subst_prime,subst_bound,subst_columnData,subst_entry]
  ipra_scope l sh _
  exact floor_of_equal _ _ _ _ hp
    (rationalEq_of_eq (column_body_at (sh B) (entry (sh A) (sh i)) (sh j) l))
    (atLeast_multiply hp (cell_bound a hi hl) (cell_bound b hl hj))

theorem product (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] bound p A m k s) (b : Γ ⊢[PRAAx] bound p B k r t) :
    Γ ⊢[PRAAx] bound p (matMul A B m k r) m r (s+t) := by
  unfold bound boundRow
  ipra_enter [hi,hj] with [hp,a,b] using [subst_prime,subst_bound,subst_cell,subst_matMul,subst_atLeast]
  exact product_cell hp a b hi hj

theorem difference (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] bound p A m k s) (b : Γ ⊢[PRAAx] bound p B m k s) :
    Γ ⊢[PRAAx] bound p (matSub A B m k) m k s := by
  unfold bound boundRow
  ipra_enter [hi,hj] with [hp,a,b] using [subst_prime,subst_bound,subst_cell,subst_matSub,subst_atLeast]
  exact floor_of_equal _ _ _ _ hp (rationalEq_of_eq (matSub_at _ _ _ _ _ _ hi hj))
    (atLeast_subtract hp (cell_bound a hi hj) (cell_bound b hi hj))

#print axioms product
#print axioms difference

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
