import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLeftInverse
import IPRADerivations.Analysis.Polynomials.Products.RationalDiagonalTail
import IPRADerivations.Analysis.Polynomials.Products.RationalSplitColumns
import IPRADerivations.Core.SpecializeTactic

/-! # Local weights for a right change of constant polynomial columns

Evaluating the changed table gives the rational matrix product at every
argument. An integral multiple of that product therefore controls every
coefficient. For a graph basis it suffices to clear a map that recovers
the original columns from their measurements. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 8800

namespace LeanProofs.IPRA.Analysis.RationalConstantMatrix

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArithmetic (recode subst_recode)
open RationalFullRankSolver (fullColumns leftInverse left_inverse)
open RationalGaussianEmbedding (embed subst_embed embed_recode)
open RationalGraphColumns (S changeTable change_evaluation scaled_map_clears_of_eq subst_changeTable)
open RationalIntegralColumns (weightedTail weightedRow)
open RationalLocalInversion (scaleMat subst_scaleMat integral_scale_at)
open RationalMatrixAlgebra
open RationalPolynomialDot (value subst_value)
open RationalRowSpanGaussianEmbedding (matrix_lookup subst_matrix)
open RationalWeightedLocal (subst_coefficients)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B C p b x X R E L r l d i j : PTm n}

def constantEntry (C x d : PTm n) := Fm.all
  (value (Syn.shift C) (Syn.shift d) (var 0) ≐ embed (Syn.shift x))

def constantRow (A B i r d : PTm n) := Fm.all (lt (var 0) (Syn.shift r) ⟶
  constantEntry (cell (Syn.shift A) (Syn.shift i) (var 0))
    (cell (Syn.shift B) (Syn.shift i) (var 0)) (Syn.shift d))

def constantTable (A B X r d : PTm n) := Fm.all (lt (var 0) (Syn.shift X) ⟶
  constantRow (Syn.shift A) (Syn.shift B) (var 0) (Syn.shift r) (Syn.shift d))

ipra_subst constantEntry [Syn.shift_subst,Syn.subst_shift,subst_value,subst_embed]
ipra_subst constantRow [Syn.shift_subst,Syn.subst_shift,subst_constantEntry,subst_cell]
ipra_subst constantTable [Syn.shift_subst,Syn.subst_shift,subst_constantRow]

theorem of_buffer (e : Γ ⊢[PRAAx] C ≐ buffer x d) : Γ ⊢[PRAAx] constantEntry C x d := by
  unfold constantEntry
  ipra_enter with [e] using [subst_buffer]
  exact (RationalPolynomialDot.congr e).eqTrans (buffer_evaluation _ _ _)

theorem of_recode (e : Γ ⊢[PRAAx] C ≐ buffer (recode x) d) : Γ ⊢[PRAAx] constantEntry C x d := by
  unfold constantEntry
  ipra_enter with [e] using [subst_buffer,subst_recode]
  exact (RationalPolynomialDot.congr e).eqTrans ((buffer_evaluation _ _ _).eqTrans (embed_recode _))

theorem constant_at (z : PTm n) (eq : Γ ⊢[PRAAx] constantTable A B X r d)
    (hi : Γ ⊢[PRAAx] lt i X) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] value (cell A i j) d z ≐ embed (cell B i j) := by
  ipra_specialize eq at i as row with [hi] using [constantTable,subst_constantRow]
  ipra_specialize row at j as c with [hj] using [constantRow,subst_constantEntry,subst_cell]
  ipra_elim c at z using [constantEntry,subst_value,subst_embed]

theorem change_constant (C l : PTm n) (eq : Γ ⊢[PRAAx] constantTable A B X r d) :
    Γ ⊢[PRAAx] constantTable (changeTable A C X r l d) (matMul B C X r l) X l d := by
  unfold constantTable constantRow
  ipra_enter [hi,hj] with [eq] using [subst_constantEntry,subst_constantTable,subst_changeTable,
    subst_cell,subst_matMul]
  unfold constantEntry
  ipra_enter with [hi,hj,eq] using [subst_constantTable,subst_changeTable,subst_cell,subst_matMul]
  refine Prf.eqTrans ?_ (matMul_cell_embedding _ _ _ _ _ _ _ hi hj).eqSymm
  refine change_evaluation _ _ _ _ _ _ _ _ _ _ _ hi hj ?_
  ipra_enter [ht] with [eq,hi,hj] using [subst_constantTable,subst_matrix]
  exact .andI ((matrix_lookup _ _ _ _ _ hi ht).eqTrans (constant_at _ eq hi ht).eqSymm)
    (matrix_lookup _ _ _ _ _ ht hj)

theorem weighted_constant (hp : Γ ⊢[PRAAx] prime p)
    (eq : Γ ⊢[PRAAx] constantTable A B X r d)
    (hb : Γ ⊢[PRAAx] integralRect p (scaleMat b B X r) X r) :
    Γ ⊢[PRAAx] weightedTail p b A X zero r d := by
  unfold weightedTail weightedRow
  ipra_enter [hi,hj,_lo] with [hp,eq,hb] using [subst_prime,subst_constantTable,subst_integralRect,
    subst_scaleMat,subst_coefficients,subst_cell]
  refine RationalWeightedLocal.of_values ?_
    (RationalWeightedLocal.constant _ hp (integral_scale_at hb hi hj))
  ipra_enter with [hi,hj,eq] using [subst_constantTable,subst_value,subst_cell,subst_buffer]
  exact (constant_at _ eq hi hj).eqTrans (buffer_evaluation _ _ _).eqSymm

theorem constant_change (hp : Γ ⊢[PRAAx] prime p)
    (eq : Γ ⊢[PRAAx] constantTable A B X r d)
    (hc : Γ ⊢[PRAAx] integralRect p (scaleMat b (matMul B C X r l) X l) X l) :
    Γ ⊢[PRAAx] weightedTail p b (changeTable A C X r l d) X zero l d :=
  weighted_constant hp (change_constant C l eq) hc

theorem constant_graph_of_eq (hp : Γ ⊢[PRAAx] prime p)
    (eq : Γ ⊢[PRAAx] constantTable A B X r d)
    (recov : Γ ⊢[PRAAx] matEq B (matMul E (matMul R B L X r) X L r) X r)
    (hc : Γ ⊢[PRAAx] integralRect p (scaleMat b E X L) X L) :
    Γ ⊢[PRAAx] weightedTail p b (changeTable A (S (matMul R B L X r) L r) X r r d) X zero r d :=
  constant_change hp eq (scaled_map_clears_of_eq hp hc recov)

theorem constant_graph_of_left (hp : Γ ⊢[PRAAx] prime p)
    (eq : Γ ⊢[PRAAx] constantTable A B X r d)
    (inv : Γ ⊢[PRAAx] matEq (matMul E R X L X) (identityMat X) X X)
    (hc : Γ ⊢[PRAAx] integralRect p (scaleMat b E X L) X L) :
    Γ ⊢[PRAAx] weightedTail p b (changeTable A (S (matMul R B L X r) L r) X r r d) X zero r d :=
  constant_graph_of_eq hp eq (matEq_trans (matEq_symm (matMul_id_left _ _ _))
    (matEq_trans (matMul_congr_left _ _ _ _ (matEq_symm inv)) (matMul_assoc _ _ _ _ _ _ _))) hc

theorem constant_graph (hp : Γ ⊢[PRAAx] prime p)
    (eq : Γ ⊢[PRAAx] constantTable A B X r d)
    (hr : Γ ⊢[PRAAx] fullColumns R L X)
    (hc : Γ ⊢[PRAAx] integralRect p (scaleMat b (leftInverse R L X) X L) X L) :
    Γ ⊢[PRAAx] weightedTail p b (changeTable A (S (matMul R B L X r) L r) X r r d) X zero r d :=
  constant_graph_of_left hp eq (left_inverse _ _ _ hr) hc

#print axioms of_recode
#print axioms constant_change
#print axioms constant_graph

end LeanProofs.IPRA.Analysis.RationalConstantMatrix
