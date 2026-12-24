import IPRADerivations.Analysis.LinearAlgebra.Local.RationalActionProductBlock
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalActionProductStart
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMonomialZero
import IPRADerivations.Core.OffsetOrder

/-! # An action product with one distinguished factor -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalCyclicProduct (actionProduct actionProduct_succ actionProduct_block
  actionProduct_start subst_actionProduct)
open RationalCyclicAction (power)
open RationalMatrixAlgebra (matEq matEq_symm matEq_trans matEq_of_eq matMul
  matMul_congr_left matMul_congr_right matMul_id_left subst_matEq)
open RationalStarAlgebraTraceForm (regRep regRep_congr_matEq algCoords_regRep)
open private product_identity_rows from IPRADerivations.Analysis.LinearAlgebra.Local.RationalMonomialZero

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n : PTm 1}

/-- Each factor after the distinguished position acts once on its value.
The product length can be independent of the period. -/
theorem PeriodicAction.actionProduct_single (t : PeriodicAction M x p S n)
    {A B : PTm 2} {i N v z : PTm 1}
    (hi : lt i N ∈ theory M x)
    (ident : ∀ k, matEq (inst2 B k z) p.e p.d one ∈ theory M x)
    (hit : matEq (inst2 A i z) v p.d one ∈ theory M x)
    (miss : ∀ k, lt k N ∈ theory M x → neg (i ≐ k) ∈ theory M x →
      matEq (inst2 A k z) p.e p.d one ∈ theory M x) :
    matEq (actionProduct A p.E p.e S p.d z N)
      (matMul (power S p.d (monus N (succ i))) v p.d p.d one) p.d one ∈ theory M x := by
  have comm := ipra_fact [ord := t.source] => ord.andE₁.andE₁
  have init := product_identity_rows t (F := A) (k := i) (y := z) (by
    intro k hk
    exact miss k (ipra_fact [hk,hi] => Order.lt_trans hk hi)
      (ipra_fact [hk] => Order.ne_symm (Common.ne_of_lt hk)))
  have start : matEq v (actionProduct A p.E p.e S p.d z (succ i)) p.d one ∈ theory M x := by
    ipra_derive [init,hit,comm,u := t.unit]
    have fixed := matEq_trans (matMul_congr_right S p.d p.d one init) u
    exact matEq_symm (ipra_chain matEq_trans [
      matEq_of_eq (actionProduct_succ A p.E p.e S p.d z i),
      matMul_congr_right (regRep p.E p.d (inst2 A i z)) p.d p.d one fixed,
      algCoords_regRep p.E p.e p.d (inst2 A i z) comm.andE₁,hit])
  let r := monus N (succ i)
  have len : (succ i + r ≐ N) ∈ theory M x := by
    ipra_derive [hi]
    exact (eq_add_of_le (a := succ i) hi).eqSymm
  have cut := actionProduct_block (B := B) (k := r) start (by
    intro k hk
    have small : lt (succ i + k) N ∈ theory M x := by
      ipra_derive [hk,len]
      exact lt_congr (.eqRefl _) len (Order.add_lt_add_left (succ i) hk)
    have off : neg (i ≐ succ i + k) ∈ theory M x := by
      ipra_derive []
      exact Common.ne_of_lt (a := i) (le_add_right (succ i) k)
    ipra_derive [a := ident k,b := miss _ small off]
    exact matEq_trans a (matEq_symm b))
  have tail := product_identity_rows t (F := B) (k := r) (y := z) (fun k _ => ident k)
  ipra_derive [len,cut,tail,comm,step := actionProduct_start B v z r comm t.action]
  ipra_rw [len] at cut using [subst_matEq,subst_actionProduct]
  have id := matEq_trans (regRep_congr_matEq (E := p.E) tail) comm.andE₁.andE₂.andE₁
  exact ipra_chain matEq_trans [matEq_symm cut,step,
    matMul_congr_left (matMul (power S p.d r) v p.d p.d one) p.d p.d one id,
    matMul_id_left _ _ _]

/-- The seed payload also supplies a constant reader for the unit. -/
theorem seed_identity (E e d i z k : PTm 1) :
    matEq (inst2 (sndT (fstT (var 1))) k (seedData E e d i z)) e d one ∈ theory M x := by
  ipra_derive []
  apply matEq_of_eq
  ipra_eval [seedData]

#print axioms PeriodicAction.actionProduct_single
#print axioms seed_identity

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
