import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalWeightedFubini

/-! # Exchanging two weighted rational sums

The two tables use transposed indices and can have different lengths.
Only their weighted entries must agree. Each table, each weight family
and each outer summand can use its own parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Analysis.RationalWeightedExchange

open_ipra
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_commutative)
open RationalFiniteSum (sum)
open RationalFiniteFubini (row column rowFirst row_sum_at column_sum_at)
open GaussianRationalFubini (rowBody row_entry)
open RationalWeightedFubini (weighted weighted_at weighted_row column_of_terms)
open RationalKernel (sum_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- For a fixed j, compare all entries with i < N after weighting. -/
def sameColumn (A B : PTm 3) (a b : PTm 2) (N z t u v j : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    multiply (inst2 a (var 0) (Syn.shift u)) (inst3 A (var 0) (Syn.shift j) (Syn.shift z)) ≐
    multiply (inst2 b (Syn.shift j) (Syn.shift v)) (inst3 B (Syn.shift j) (var 0) (Syn.shift t)))
ipra_subst sameColumn [Syn.subst_shift,Syn.shift_subst,subst_multiply,subst_inst2,subst_inst3]

theorem column_eq_row (A B : PTm 3) (a b : PTm 2) (N z t u v j : PTm n)
    (h : Γ ⊢[PRAAx] sameColumn A B a b N z t u v j) :
    Γ ⊢[PRAAx] column (weighted A a) j N (pairT z u) ≐ row (weighted B b) j N (pairT t v) := by
  refine column_of_terms A a (rowBody (weighted B b)) j N z u (pairT j (pairT t v)) ?_
  unfold sameColumn at h
  ipra_enter [hi] using [subst_pairT]
  ipra_scope i _ _ shifting [j,z,t,u,v]
  rw [← GaussianRationalFubini.row_body_at]
  exact ipra_chain [
    multiply_commutative (inst3 A i j' z') (inst2 a i u'),
    h.allOpen.wk.impE hi,
    multiply_commutative (inst2 b j' v') (inst3 B j' i t'),
    ← weighted_at B b j' i t' v',
    ← row_entry (weighted B b) j' i (pairT t' v')]

theorem exchange_rows (A B : PTm 3) (a b : PTm 2) (N M z t u v : PTm n)
    (cells : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      sameColumn A B a b (Syn.shift N) (Syn.shift z) (Syn.shift t)
        (Syn.shift u) (Syn.shift v) (var 0))) :
    Γ ⊢[PRAAx] rowFirst (weighted A a) N M (pairT z u) ≐
      rowFirst (weighted B b) M N (pairT t v) := by
  refine (RationalFiniteFubini.fubini (weighted A a) N M (pairT z u)).eqTrans
    (sum_eq _ _ _ _ _ ?_)
  ipra_enter [hj] using [subst_pairT]
  exact ipra_chain [
    column_sum_at _ _ _ _,
    column_eq_row A B a b _ _ _ _ _ _ (cells.allOpen.wk.impE hj),
    ← row_sum_at _ _ _ _]

theorem sum_rows (A : PTm 3) (a f : PTm 2) (N M z u x : PTm n)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ multiply (inst2 a (var 0) (Syn.shift u))
        (row A (var 0) (Syn.shift M) (Syn.shift z)))) :
    Γ ⊢[PRAAx] sum f N x ≐ rowFirst (weighted A a) N M (pairT z u) := by
  refine sum_eq _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_pairT]
  ipra_scope i _ _ shifting [M,z,u]
  exact ipra_chain [
    rows.allOpen.wk.impE hi,
    multiply_commutative _ _,
    ← weighted_row A a i M' z' u',
    ← row_sum_at (weighted A a) i M' (pairT z' u')]

/-- If aᵢ Aᵢⱼ = bⱼ Bⱼᵢ, summing the two weighted row families gives equal codes. -/
theorem exchange (A B : PTm 3) (a b f g : PTm 2) (N M z t u v x y : PTm n)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ multiply (inst2 a (var 0) (Syn.shift u))
        (row A (var 0) (Syn.shift M) (Syn.shift z))))
    (cols : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      inst2 g (var 0) (Syn.shift y) ≐ multiply (inst2 b (var 0) (Syn.shift v))
        (row B (var 0) (Syn.shift N) (Syn.shift t))))
    (cells : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      sameColumn A B a b (Syn.shift N) (Syn.shift z) (Syn.shift t)
        (Syn.shift u) (Syn.shift v) (var 0))) :
    Γ ⊢[PRAAx] sum f N x ≐ sum g M y :=
  (sum_rows A a f N M z u x rows).eqTrans ((exchange_rows A B a b N M z t u v cells).eqTrans
    (sum_rows B b g M N t v y cols).eqSymm)

#print axioms subst_sameColumn
#print axioms column_eq_row
#print axioms exchange_rows
#print axioms sum_rows
#print axioms exchange

end LeanProofs.IPRA.Analysis.RationalWeightedExchange
