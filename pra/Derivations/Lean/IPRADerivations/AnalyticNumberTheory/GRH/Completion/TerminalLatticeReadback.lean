import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeReverse

/-! Read the unscaled relation on the first basis vector as a
rational coefficient relation in the monic quotient. No independence
of the powers of the inverse element is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSpan

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open TerminalIndexedCompanion (unit subst_unit)
open TerminalIndexedLattice (walk start subst_walk)
open TerminalIndexedMatrix (lift same sameRow mul compose refl trans symm assoc get subst_lift subst_mul subst_same)
open TerminalLatticeMap (cells)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open Primes (prime)
open RationalMonicScalarNorm (multiplicationMatrix)
open TerminalCrossScalar (rows subst_rows)
open TerminalIndexedColumn (at_first)
open TerminalIndexedOrbit (column vector at_row)
open TerminalIndexedRelation (term)
open TerminalIndexedMatrix (lift_product)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open RationalGaussianEmbedding (embed_eq_iff)
open TerminalInverseCheck (witness)
open TerminalInverseColumn (regular represented)

theorem unscaled_table (F G X m : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (hx : Γ ⊢[PRAAx] generated two F G X m zero zero) :
    Γ ⊢[PRAAx] same (lift (fiber X (unit m) m zero) m) (shortTable two F G m zero zero) m := by
  unfold same sameRow
  ipra_enter [hi,hj] with [hm,len,hf,hx] using [subst_length,subst_rowShape,subst_generated,
    subst_fiber,subst_unit,subst_shortTable,subst_lift]
  ipra_scope [i,j] sh Δ shifting [F,G,X,m]
  have a := TerminalIndexedColumn.get (fiber_column X' (unit m') m' zero j hm hj) hi
  have b := get (all_agree two F' G' X' m' zero zero j PhiLower.prime_two hm len hf hx) hi hm
  have c := TerminalIndexedColumn.get (column two F' G' m' one zero zero zero j hj) hi
  exact (a.eqTrans b).eqTrans c.eqSymm

theorem read_relation (F G X C m : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (hx : Γ ⊢[PRAAx] generated two F G X m zero zero)
    (h : Γ ⊢[PRAAx] annihilates X C m) :
    Γ ⊢[PRAAx] TerminalIndexedRelation.relation two F G m one zero zero zero C := by
  have u := unscaled_table F G X m hm len hf hx
  have e := all_agree two F G X m zero zero m PhiLower.prime_two hm len hf hx
  unfold TerminalIndexedRelation.relation
  ipra_enter [hi] with [hm,u,e,h] using [subst_annihilates,subst_agrees,subst_shortTable,subst_same,
    subst_lift,subst_fiber,subst_unit,TerminalIndexedRelation.subst_point]
  ipra_scope i sh Δ shifting [F,G,X,C,m]
  let B := TerminalIndexedOrbit.basis two F' G' m' one zero zero zero
  let V := rows C' m'
  have a := get (compose u (refl (lift V m') m')) hi hm
  have b := get (lift_product (Γ := Δ) B V m') hi hm
  have c := at_row F' (vector two F' G' m' one zero zero zero m') m' i hi
  unfold TerminalIndexedRelation.point
  apply (embed_eq_iff _ _).iffMp
  exact ((((c.eqSymm.eqTrans (get e hi hm).eqSymm).eqTrans (at_first h hi)).eqTrans a).eqTrans
    b.eqSymm).eqTrans (matrix_lookup _ _ _ _ _ hi hm)

#print axioms unscaled_table
#print axioms read_relation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSpan
