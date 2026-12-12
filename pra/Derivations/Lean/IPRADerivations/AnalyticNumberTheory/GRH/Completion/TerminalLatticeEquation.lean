import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePowers

/-! Lift the computed scalar annihilator to a matrix relation.
A translator acts on the entire power table, with the same signed
charge and the same coefficients for every input column. -/

set_option autoImplicit false
set_option maxHeartbeats 395000
set_option maxRecDepth 8200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSpan

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open Primes (prime)
open TerminalCrossScalar (rows subst_rows)
open TerminalIndexedColumn (equal compose_at)
open TerminalIndexedCompanion (unit subst_unit)
open TerminalIndexedLattice (walk subst_walk)
open TerminalIndexedMatrix (same sameRow lift mul compose refl assoc get subst_lift subst_mul)
open TerminalIndexedSolver (solution solve)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def shortTable (p F G m a b : PTm n) :=
  lift (TerminalIndexedOrbit.basis p F G m one a b zero) m

ipra_subst shortTable [subst_lift,TerminalIndexedOrbit.subst_basis]

theorem translate_table (p F G X m a b k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hx : Γ ⊢[PRAAx] generated p F G X m a b)
    (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] same (mul (translator F m k) (shortTable p F G m a b) m)
      (lift (fiber X (unit m) m k) m) m := by
  unfold same sameRow
  ipra_enter [hi,hj] with [hp,hm,len,hf,hx,hk] using [Fermat.subst_prime,subst_length,subst_rowShape,
    subst_generated,subst_mul,subst_translator,subst_shortTable,subst_lift,subst_fiber,subst_unit]
  ipra_scope [i,j] sh Δ shifting [p,F,G,X,m,a,b,k]
  have h := TerminalIndexedOrbit.column p' F' G' m' one a' b' zero j hj
  have r := compose_at (translator F' m' k') h hi hj hm
  have e := all_agree p' F' G' X' m' a' b' j hp hm len hf hx
  have t := translate F' (TerminalIndexedOrbit.vector p' F' G' m' one a' b' zero j)
    (walk X' (unit m') m' j) m' i k' hi hk e
  exact (r.eqTrans t).eqTrans (TerminalIndexedColumn.get
    (fiber_column X' (unit m') m' k' j hk hj) hi).eqSymm

private theorem first_at (p F G m a b C : PTm n)
    (h : Γ ⊢[PRAAx] TerminalIndexedRelation.relation p F G m one a b zero C) :
    Γ ⊢[PRAAx] equal (TerminalIndexedRelation.term p F G m one a b zero m)
      (mul (shortTable p F G m a b) (lift (rows C m) m) m) m zero zero := by
  unfold equal shortTable
  ipra_enter [hr] with [h] using [TerminalIndexedRelation.subst_term,subst_mul,
    TerminalIndexedOrbit.subst_basis,subst_lift,subst_rows,TerminalIndexedRelation.subst_relation]
  ipra_scope i sh Δ shifting [p,F,G,m,a,b,C]
  exact TerminalIndexedRelation.at_last p' F' G' m' one a' b' zero C' i h hr

private theorem at_column (p F G X m a b C k i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hx : Γ ⊢[PRAAx] generated p F G X m a b)
    (h : Γ ⊢[PRAAx] TerminalIndexedRelation.relation p F G m one a b zero C)
    (hk : Γ ⊢[PRAAx] lt k m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (lift (walk X (unit m) m m) m) i k ≐
      cell (mul (lift (fiber X (unit m) m k) m) (lift (rows C m) m) m) i zero := by
  let T := translator F m k
  let B := shortTable p F G m a b
  let V := lift (rows C m) m
  have first := first_at p F G m a b C h
  have q := all_agree p F G X m a b m hp hm len hf hx
  have l := translate F (TerminalIndexedOrbit.vector p F G m one a b zero m)
    (walk X (unit m) m m) m i k hi hk q
  have r := compose_at T first hi hm hm
  have u := translate_table p F G X m a b k hp hm len hf hx hk
  have w := get (compose u (refl V m)) hi hm
  exact (l.eqSymm.eqTrans r).eqTrans ((get (assoc T B V m) hi hm).eqSymm.eqTrans w)

theorem of_scalar (p F G X m a b C : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hx : Γ ⊢[PRAAx] generated p F G X m a b)
    (h : Γ ⊢[PRAAx] TerminalIndexedRelation.relation p F G m one a b zero C) :
    Γ ⊢[PRAAx] relation X (unit m) m C := by
  unfold relation equal
  ipra_enter [hk,hi] with [hp,hm,len,hf,hx,h] using [Fermat.subst_prime,subst_length,subst_rowShape,
    subst_generated,TerminalIndexedRelation.subst_relation,subst_mul,subst_lift,subst_fiber,subst_unit,
    subst_walk,subst_rows]
  ipra_scope [k,i] sh Δ shifting [p,F,G,X,m,a,b,C]
  exact at_column p' F' G' X' m' a' b' C' k i hp hm len hf hx h hk hi

theorem equation (p F G X m a b : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hx : Γ ⊢[PRAAx] generated p F G X m a b) :
    Γ ⊢[PRAAx] relation X (unit m) m (solution p F G m one a b) :=
  of_scalar _ _ _ _ _ _ _ _ hp hm len hf hx (solve _ _ _ _ _ _ _ hp len hf)

#print axioms translate_table
#print axioms of_scalar
#print axioms equation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSpan
