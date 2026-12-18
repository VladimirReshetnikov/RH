import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTupleAction

/-! # Constant diagonals of translated class functions

The row read at t after translating by g is i = g⁻¹t. Write g = ib.
The relative rank of i and t is bi, so rotating the product recovers
the value at g. -/

set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalTranslatedRank

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Tuple
  (total subst_total args subst_args permutation permutes_ranks permutation_compose)
open GaussianRationalPermutationSum (range_at inverse_at)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_trans rationalEq_of_eq)
open RationalMatrixAlgebra (subst_matMul)
open RationalCyclicAction (translatedDiagonals)
open RationalMatrixTraceAndProjectors (constantDiagonal)

variable {n : ℕ} {Γ : List (Fm PTm n)} {c : PTm 2} {m u v i j p d f g t : PTm n}

def centralRow (c : PTm 2) (m u v i : PTm n) :=
  let mul := fun a b => inst2 (permutation false) b (pairT a (Syn.shift u))
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    rationalEq (inst2 c (mul (Syn.shift i) (var 0)) (Syn.shift v))
      (inst2 c (mul (var 0) (Syn.shift i)) (Syn.shift v)))

def central (c : PTm 2) (m u v : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    centralRow c (Syn.shift m) (Syn.shift u) (Syn.shift v) (var 0))

ipra_subst centralRow [Syn.shift_subst,Syn.subst_shift,subst_rationalEq,subst_inst2]
ipra_subst central [Syn.shift_subst,Syn.subst_shift,subst_centralRow]

theorem central_at (h : Γ ⊢[PRAAx] central c m u v)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] rationalEq (inst2 c (inst2 (permutation false) j (pairT i u)) v)
      (inst2 c (inst2 (permutation false) i (pairT j u)) v) := by
  ipra_specialize h at i as row with [hi] using [central,subst_centralRow]
  ipra_elim row at j with [hj] using [centralRow,subst_rationalEq,subst_inst2]

theorem tuple_coefficient (hp : Γ ⊢[PRAAx] le two p)
    (hc : Γ ⊢[PRAAx] central c (total p d f) (args p d f) v)
    (hg : Γ ⊢[PRAAx] lt g (total p d f)) (ht : Γ ⊢[PRAAx] lt t (total p d f)) :
    let u := args p d f
    Γ ⊢[PRAAx] rationalEq (cell (tupleTable c p d f v) (inst2 (permutation true) t (pairT g u)) t)
      (inst2 c g v) := by
  intro u
  let inv := fun a b => inst2 (permutation true) b (pairT a u)
  let mul := fun a b => inst2 (permutation false) b (pairT a u)
  let i := inv g t
  let b := inv i g
  have hi : Γ ⊢[PRAAx] lt i (total p d f) := range_at _ _ _ _ (permutes_ranks hp hg).andE₂.andE₁ ht
  have pi := permutes_ranks hp hi
  have hb : Γ ⊢[PRAAx] lt b (total p d f) := range_at _ _ _ _ pi.andE₂.andE₁ hg
  have prod : Γ ⊢[PRAAx] mul i b ≐ g := inverse_at _ _ _ _ _ pi.andE₂.andE₂.andE₂ hg
  have comp : Γ ⊢[PRAAx] i ≐ inv b (inv i t) :=
    (congrInst2 _ (.eqRefl t) (Common.congrPairT prod.eqSymm (.eqRefl u))).eqTrans
      (permutation_compose hp hi hb ht)
  have eq : Γ ⊢[PRAAx] mul b i ≐ inv i t :=
    (congrInst2 _ comp (.eqRefl (pairT b u))).eqTrans (inverse_at _ _ _ _ _
      (permutes_ranks hp hb).andE₂.andE₂.andE₂ (range_at _ _ _ _ pi.andE₂.andE₁ ht))
  refine rationalEq_trans (rationalEq_of_eq ((translates_at _ c u v hi ht).eqTrans
    (congrInst2 c eq.eqSymm (.eqRefl v)))) ?_
  exact rationalEq_trans (central_at hc hb hi) (rationalEq_of_eq (congrInst2 c prod (.eqRefl v)))

theorem tuple_diagonals (hp : Γ ⊢[PRAAx] le two p)
    (hc : Γ ⊢[PRAAx] central c (total p d f) (args p d f) v) :
    let m := total p d f
    Γ ⊢[PRAAx] translatedDiagonals tupleAction c (tupleTable c p d f v) m m
      (pairT m (args p d f)) v := by
  dsimp only [translatedDiagonals,constantDiagonal]
  ipra_enter [hg,ht] with [hp,hc] using [subst_central,subst_total,subst_args,
    subst_rationalEq,subst_cell,subst_matMul,subst_inst2,subst_tupleTable,subst_pairT]
  ipra_rw [tuple_action_at] using [subst_matMul,subst_rationalEq,subst_cell]
  exact rationalEq_trans (RationalPermutationMatrix.mul_at _ (permutes_ranks hp hg).andE₂.andE₁ ht ht)
    (tuple_coefficient hp hc hg ht)

#print axioms tuple_coefficient
#print axioms tuple_diagonals

end LeanProofs.IPRA.Analysis.RationalTranslatedRank
