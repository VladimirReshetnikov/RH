import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeCollect

/-! An integral matrix acting identically in every generating block
induces an explicit integral action on the minimizing lattice.
The blocks themselves need not be independent. -/

set_option autoImplicit false
set_option maxHeartbeats 270000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSpan

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open Primes (prime)
open RationalDeterminantPrimeIntegral (integralMatrix)
open RationalMatrixProductDeterminant (product)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open TerminalIndexedColumn (compose_at)
open TerminalIndexedMatrix (lift same sameRow mul compose trans assoc symm get refl lift_product
  subst_lift subst_mul subst_same)
open TerminalLatticeMap (carries)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def preserved (a : Bool) (X B m Y N : PTm n) :=
  let D := lift (block a (Syn.shift X) (Syn.shift B) (Syn.shift m) (var 0)) (Syn.shift m)
  Fm.all (lt (var 0) (Syn.shift m) ⟶ same (mul (Syn.shift Y) D (Syn.shift m))
    (mul D (lift (Syn.shift N) (Syn.shift m)) (Syn.shift m)) (Syn.shift m))

ipra_subst preserved [subst_same,subst_mul,subst_lift,subst_block,Syn.shift_subst,Syn.subst_shift]

theorem in_basis (p L D m Y N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] nonzero (determinant L m))
    (h : Γ ⊢[PRAAx] same (mul Y (lift D m) m) (mul (lift D m) (lift N m) m) m) :
    Γ ⊢[PRAAx] same (mul Y (lift D m) m)
      (mul (lift L m) (lift (product (coords L D m) N m) m) m) m := by
  have e := solved p L D m hp hn
  have t := compose e (refl (lift N m) m)
  have v := assoc (Γ := Γ) (lift L m) (lift (coords L D m) m) (lift N m) m
  have w := compose (refl (lift L m) m) (symm (lift_product (Γ := Γ) (coords L D m) N m))
  exact trans (trans h t) (trans v w)

theorem image_at (a : Bool) (p X B m Y N i j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hn : Γ ⊢[PRAAx] nonzero (determinant B m))
    (h : Γ ⊢[PRAAx] preserved a X B m Y N)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (mul Y (lift (basis p X B m) m) m) i j ≐
      cell (mul (lift (basis p X B m) m) (lift (collect a X B m (index p X B m) N) m) m) i j := by
  let u := index p X B m
  have hm := le_trans (Common.one_le_succ j) hj
  have q := pick_lt (!a) m u j hm
  ipra_specialize h at (pick a m u j) as t with [pick_lt a m u j hm]
    using [preserved,subst_same,subst_mul,subst_lift,subst_block]
  have e := in_basis p (basis p X B m) (block a X B m (pick a m u j)) m Y N
    hp (nonsingular p X B m hp hn) t
  have first := compose_at Y (picked a X B m u j hj) hi hj q
  have last := compose_at (lift (basis p X B m) m) (image_column a X B m u N j hj) hi hj q
  exact first.eqTrans ((get e hi q).eqTrans last.eqSymm)

theorem transport (a : Bool) (p X B m Y N : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hn : Γ ⊢[PRAAx] nonzero (determinant B m))
    (t : Γ ⊢[PRAAx] integralMatrix p N m) (h : Γ ⊢[PRAAx] preserved a X B m Y N) :
    Γ ⊢[PRAAx] carries p Y (basis p X B m) (basis p X B m)
      (collect a X B m (index p X B m) N) m := by
  refine .andI (collect_integral a p X B m N hp hn t) ?_
  unfold same sameRow
  ipra_enter [hi,hj] with [hp,hn,h] using [Fermat.subst_prime,subst_nonzero,subst_determinant,
    subst_preserved,subst_mul,subst_lift,subst_basis,subst_collect,subst_index]
  ipra_scope [i,j] sh Δ shifting [p,X,B,m,Y,N]
  exact image_at a p' X' B' m' Y' N' i j hp hn h hi hj

#print axioms transport

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSpan
