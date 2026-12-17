import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTwoByTwo
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPositiveDefiniteInverse
import IPRADerivations.Analysis.RationalArithmetic.Representations.NaturalCodeTactic

/-! # The four scalar identities for a two-by-two product -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalTwoByTwo

open_ipra

open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalAlgebra (add_congr multiply_congr)
open RationalArithmetic (add multiply)
open RationalGaussianEmbedding (scalarZero scalarOne)
open RationalMatrixAlgebra

open RationalFiniteSum (sum term)
open RationalRowSpanGaussianEmbedding (columnBody column_body_at)
open RationalDivision (add_zero_left add_rationalEq_congr rationalEq_refl rationalEq_recode)
open private sum_zero_eq_scalarZero from
  IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPositiveDefiniteInverse

variable {n : ℕ} {Γ : List (Fm PTm n)} {i j m k : PTm n}

theorem sum_two (f : PTm 2) (x : PTm n) :
    Γ ⊢[PRAAx] sum f two x ≐ add (term f zero x) (term f one x) := by
  have e := (RationalFiniteSum.sum_succ (Γ := Γ) f zero x).eqTrans
    ((add_congr (sum_zero_eq_scalarZero f x) (.eqRefl _)).eqTrans (add_zero_left _))
  exact (RationalFiniteSum.sum_succ f one x).eqTrans ((add_congr e (.eqRefl _)).eqTrans
    (add_rationalEq_congr (rationalEq_recode _) (rationalEq_refl _)))

def dot (a b c d : PTm n) := add (multiply a c) (multiply b d)

theorem product_at (A B : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (matMul A B m two k) i j ≐
      dot (cell A i zero) (cell A i one) (cell B zero j) (cell B one j) :=
  (matMul_cell A B m two k i j hi hj).eqTrans ((sum_two columnBody _).eqTrans
    (add_congr (column_body_at _ _ _ _) (column_body_at _ _ _ _)))

theorem dot_congr {a b c d u v w x : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ u) (hb : Γ ⊢[PRAAx] b ≐ v)
    (hc : Γ ⊢[PRAAx] c ≐ w) (hd : Γ ⊢[PRAAx] d ≐ x) :
    Γ ⊢[PRAAx] dot a b c d ≐ dot u v w x :=
  add_congr (multiply_congr ha hc) (multiply_congr hb hd)

theorem low : Γ ⊢[PRAAx] lt (zero : PTm n) two := Common.one_le_two
theorem high : Γ ⊢[PRAAx] lt (one : PTm n) two := le_refl _

theorem product {a b c d e f g h u v w x : PTm n}
    (p : Γ ⊢[PRAAx] dot a b e g ≐ u) (q : Γ ⊢[PRAAx] dot a b f h ≐ v)
    (r : Γ ⊢[PRAAx] dot c d e g ≐ w) (s : Γ ⊢[PRAAx] dot c d f h ≐ x) :
    Γ ⊢[PRAAx] matEq (matMul (square a b c d) (square e f g h) two two two)
      (square u v w x) two two := by
  have a0 := at00 (Γ := Γ) a b c d
  have a1 := at01 (Γ := Γ) a b c d
  have a2 := at10 (Γ := Γ) a b c d
  have a3 := at11 (Γ := Γ) a b c d
  have b0 := at00 (Γ := Γ) e f g h
  have b1 := at01 (Γ := Γ) e f g h
  have b2 := at10 (Γ := Γ) e f g h
  have b3 := at11 (Γ := Γ) e f g h
  apply of_entries
  · exact (product_at _ _ low low).eqTrans ((dot_congr a0 a1 b0 b2).eqTrans (p.eqTrans (at00 _ _ _ _).eqSymm))
  · exact (product_at _ _ low high).eqTrans ((dot_congr a0 a1 b1 b3).eqTrans (q.eqTrans (at01 _ _ _ _).eqSymm))
  · exact (product_at _ _ high low).eqTrans ((dot_congr a2 a3 b0 b2).eqTrans (r.eqTrans (at10 _ _ _ _).eqSymm))
  · exact (product_at _ _ high high).eqTrans ((dot_congr a2 a3 b1 b3).eqTrans (s.eqTrans (at11 _ _ _ _).eqSymm))

#print axioms sum_two
#print axioms product

end LeanProofs.IPRA.Analysis.RationalTwoByTwo
