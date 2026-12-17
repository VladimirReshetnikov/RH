import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.RationalMonicResidueRing
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicScalarAction
import IPRADerivations.Core.SpecializeTactic
import IPRADerivations.Core.AlgebraTactics

/-! # Determinant congruence modulo a monic polynomial

Control the partial product of a permutation word and then the
partial sum over signed words. Equal residues of the entries give
equal actions of the two determinants on the power basis. -/

set_option autoImplicit false
set_option maxHeartbeats 430000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Analysis.RationalMonicResidues

open_ipra
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit_bound)
open GaussianPolynomialDeterminant (determinant partialDeterminant subst_partialDeterminant
  prefix_zero prefix_length prefix_succ wordCode)
open GaussianPolynomialDeterminantTerms (cell subst_cell stage stage_zero stage_succ stage_length
  subst_stage tableShape subst_tableShape factor_length sign_canonical term term_length)
open RationalMonicAction (action actions)
open RationalPolynomialDeterminantTermsGaussianEmbedding (embeddedTable embedded_shape)
open RationalScalarRows (rows scalar reduced)
open RationalSquareComposition (same)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def row (F m A B d k i : PTm n) : Fm PTm n := .all (lt (var 0) (Syn.shift k) ⟶
  reduce (Syn.shift F) (Syn.shift m) (cell (Syn.shift A) (Syn.shift i) (var 0)) (Syn.shift d) ≐
  reduce (Syn.shift F) (Syn.shift m) (cell (Syn.shift B) (Syn.shift i) (var 0)) (Syn.shift d))

def matrix (F m A B d h k : PTm n) : Fm PTm n := .all (lt (var 0) (Syn.shift h) ⟶
  row (Syn.shift F) (Syn.shift m) (Syn.shift A) (Syn.shift B) (Syn.shift d) (Syn.shift k) (var 0))

ipra_subst row [Syn.subst_shift,Syn.shift_subst,subst_reduce,subst_cell]
ipra_subst matrix [Syn.subst_shift,Syn.shift_subst,subst_row]

theorem get {F m A B d h k i j : PTm n} (e : Γ ⊢[PRAAx] matrix F m A B d h k)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] reduce F m (cell A i j) d ≐ reduce F m (cell B i j) d := by
  ipra_specialize e at i as r with [hi] using [matrix,subst_row]
  ipra_elim r at j with [hj] using [row,subst_reduce,subst_cell]

theorem stages (F m A B d k w j : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (ha : Γ ⊢[PRAAx] tableShape A k d) (hb : Γ ⊢[PRAAx] tableShape B k d)
    (e : Γ ⊢[PRAAx] matrix F m A B d k k) (hj : Γ ⊢[PRAAx] le j k) :
    Γ ⊢[PRAAx] reduce F m (stage A k d w j) (j*d) ≐ reduce F m (stage B k d w j) (j*d) := by
  ipra_induct_upto j using [subst_reduce,subst_stage]
  · exact congr ((stage_zero _ _ _ _).eqTrans (stage_zero _ _ _ _).eqSymm) (.eqRefl _)
  · ipra_step [ih,hi] with [hm,ha,hb,e,hj] using [subst_reduce,subst_stage,subst_tableShape,subst_matrix]
    ipra_scope i sh Δ shifting [k,d,w]
    have hk := le_trans hi hj
    have v := get e (digit_bound k' w' i hk) hk
    have f : Δ ⊢[PRAAx] succ i*d' ≐ i*d'+d' := by ipra_ring
    refine (congr (stage_succ _ _ _ _ _) f).eqTrans (Prf.eqTrans ?_ (congr (stage_succ _ _ _ _ _) f).eqSymm)
    exact multiply hm (stage_length _ _ _ _ _) (factor_length _ _ _ _ _ ha hk)
      (stage_length _ _ _ _ _) (factor_length _ _ _ _ _ hb hk) ih v

theorem signed (F m A B d k w : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (ha : Γ ⊢[PRAAx] tableShape A k d) (hb : Γ ⊢[PRAAx] tableShape B k d)
    (e : Γ ⊢[PRAAx] matrix F m A B d k k) :
    Γ ⊢[PRAAx] reduce F m (term A k d w) (k*d) ≐ reduce F m (term B k d w) (k*d) :=
  scale hm (sign_canonical k w) (stage_length _ _ _ _ _) (stage_length _ _ _ _ _)
    (stages F m A B d k w k hm ha hb e (le_refl k))

theorem partials (F m A B d k t : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (ha : Γ ⊢[PRAAx] tableShape A k d) (hb : Γ ⊢[PRAAx] tableShape B k d)
    (e : Γ ⊢[PRAAx] matrix F m A B d k k) :
    Γ ⊢[PRAAx] reduce F m (partialDeterminant A k d t) (k*d) ≐
      reduce F m (partialDeterminant B k d t) (k*d) := by
  ipra_induct_upto t using [subst_reduce,subst_partialDeterminant]
  · exact congr ((prefix_zero _ _ _).eqTrans (prefix_zero _ _ _).eqSymm) (.eqRefl _)
  · ipra_step [ih,_hi] with [hm,ha,hb,e] using [subst_reduce,subst_partialDeterminant,
      subst_tableShape,subst_matrix]
    ipra_scope i sh Δ shifting [F,m,A,B,d,k]
    have s := signed F' m' A' B' d' k' (wordCode k' i) hm ha hb e
    refine (congr (prefix_succ _ _ _ _) (.eqRefl _)).eqTrans
      (Prf.eqTrans ?_ (congr (prefix_succ _ _ _ _) (.eqRefl _)).eqSymm)
    exact plus hm (prefix_length _ _ _ _) (term_length _ _ _ _)
      (prefix_length _ _ _ _) (term_length _ _ _ _) ih s

theorem determinants (F m A B d k : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (ha : Γ ⊢[PRAAx] tableShape A k d) (hb : Γ ⊢[PRAAx] tableShape B k d)
    (e : Γ ⊢[PRAAx] matrix F m A B d k k) :
    Γ ⊢[PRAAx] reduce F m (determinant A k d) (k*d) ≐ reduce F m (determinant B k d) (k*d) :=
  partials _ _ _ _ _ _ _ hm ha hb e

theorem raw_determinants (F m A B d k : PTm n)
    (hm : Γ ⊢[PRAAx] le one m)
    (e : Γ ⊢[PRAAx] matrix F m (embeddedTable A k d) (embeddedTable B k d) d k k) :
    Γ ⊢[PRAAx] reduce F m (determinant (embeddedTable A k d) k d) (k*d) ≐
      reduce F m (determinant (embeddedTable B k d) k d) (k*d) :=
  determinants _ _ _ _ _ _ hm (embedded_shape _ _ _) (embedded_shape _ _ _) e

theorem determinant_actions (F m A B d k : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (e : Γ ⊢[PRAAx] matrix (rows F m) m (embeddedTable A k d) (embeddedTable B k d) d k k) :
    Γ ⊢[PRAAx] same (action (rows F m) (scalar F m A k d) m)
      (action (rows F m) (scalar F m B k d) m) m :=
  actions _ _ _ _ hm ((reduced F m A k d hm).eqTrans
    ((raw_determinants _ _ A B d k hm e).eqTrans (reduced F m B k d hm).eqSymm))

#print axioms stages
#print axioms signed
#print axioms partials
#print axioms determinants
#print axioms raw_determinants
#print axioms determinant_actions

end LeanProofs.IPRA.Analysis.RationalMonicResidues
