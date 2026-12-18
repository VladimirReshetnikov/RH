import IPRADerivations.Core.EvalTactics
import IPRADerivations.Analysis.LinearAlgebra.Gram.RowGramColumnHadamard
import IPRADerivations.Analysis.Optimization.Convexity.Secants.RationalConvexSecants

/-! # Weighted Gram bounds from the masses of rational columns

For each column use the sum of the absolute values of its entries.
Given squared length bounds proportional to the squares of these sums,
Hadamard's inequality charges the product of the individual estimates. -/

set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 9100

namespace LeanProofs.IPRA.Analysis.RationalColumnMass

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalL1 (qL1 subst_qL1 nonnegative_of_lower)
open GaussianRationalSyntheticBounds (subst_natCode)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalLE)
open RationalArithmetic (multiply subst_multiply)
open RationalConvexSecants (scale)
open RationalFiniteSum (term subst_sum)
open RationalGaussianEmbedding (embed subst_embed)
open RationalScalarDeterminantGaussianEmbedding (product subst_product)
open RowGramColumnHadamard (columnCaps column_weighted_gram_hadamard nonnegCaps)
open TerminalRowGramDiagonal (diagonalValue subst_diagonalValue)
open TerminalRowGramPivotOrder (determinantValue)
open TerminalRowGramTrackedColumn (pivot_sign)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def body : PTm 2 := qL1 (embed (cell (fstT (var 1)) (var 0) (sndT (var 1))))

def mass (B X j : PTm n) := RationalFiniteSum.sum body X (pairT B j)

def bounded (B X r W : PTm n) := Fm.all (lt (var 0) (Syn.shift r) ⟶
  rationalLE (mass (Syn.shift B) (Syn.shift X) (var 0)) (Syn.shift W))

def cost (W H : PTm n) := multiply (multiply W W) H

def cap (B X Q H j : PTm n) := scale Q (cost (mass B X j) H)

def vector : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  cap (fstT a) (sndT a) (fstT b) (sndT b) (var 0)

def price (B X Q H r : PTm n) := product vector r (pairT (pairT B X) (pairT Q H))

ipra_subst mass [subst_sum]
ipra_subst bounded [Syn.subst_shift,Syn.shift_subst]
ipra_subst cost
ipra_subst cap [scale]
ipra_subst price [subst_product]

theorem body_at (B j i : PTm n) :
    Γ ⊢[PRAAx] term body i (pairT B j) ≐ qL1 (embed (cell B i j)) := by
  ipra_eval [term,body]

theorem vector_at (B X Q H j : PTm n) :
    Γ ⊢[PRAAx] inst2 vector j (pairT (pairT B X) (pairT Q H)) ≐ cap B X Q H j := by
  ipra_eval [vector]

theorem hadamard (w : PTm 2) (Y b r x B X Q H : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      rationalLE (diagonalValue w (Syn.shift Y) (Syn.shift b) (Syn.shift x) (var 0))
        (cap (Syn.shift B) (Syn.shift X) (Syn.shift Q) (Syn.shift H) (var 0)))) :
    Γ ⊢[PRAAx] rationalLE (determinantValue w Y b r x) (price B X Q H r) := by
  let y := pairT (pairT B X) (pairT Q H)
  have columns : Γ ⊢[PRAAx] columnCaps w vector Y b r x y := by
    unfold columnCaps
    ipra_enter [hj] using [y]
    exact rationalLE_congr (.eqRefl _) (vector_at _ _ _ _ _).eqSymm (h.allOpen.wk.impE hj)
  refine column_weighted_gram_hadamard w vector Y b r x y ?_ columns
  unfold nonnegCaps
  ipra_enter [hj]
  exact nonnegative_of_lower _ _ (pivot_sign w _ _ _ _) (columns.allOpen.wk.impE hj)

#print axioms body_at
#print axioms vector_at
#print axioms hadamard

end LeanProofs.IPRA.Analysis.RationalColumnMass
