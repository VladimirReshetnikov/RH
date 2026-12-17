import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianPullback
import IPRADerivations.Foundations.BackwardViability
import IPRADerivations.Core.LogicTactics

/-! # Two-column tables and their three-row Gaussian Gram products -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.GaussianSmallTables

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.BackwardViability (bit_of_lt_two)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul qadd qzero ofGaussian subst_ofGaussian)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalConjugation (point point_congr)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData scalar_body_at)
open GaussianRationalRightMapRank (right_map_cell)
open ComplexLogarithmRemainder (code subst_code)
open SpreadOrthogonalProjector (adjoint adjoint_at gram)
open SpreadMatrixTrace (same subst_same)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem cellc (A : PTm n) {i j a b : PTm n} (hi : Γ ⊢[PRAAx] i ≐ a)
    (hj : Γ ⊢[PRAAx] j ≐ b) : Γ ⊢[PRAAx] cell A i j ≐ cell A a b := by
  ipra_congr (cell (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl A, hi, hj]

/-- A table equality on a two by two square follows from its four entries. -/
theorem same_of_cells {A B : PTm n}
    (h00 : Γ ⊢[PRAAx] cell A zero zero ≐ cell B zero zero)
    (h01 : Γ ⊢[PRAAx] cell A zero one ≐ cell B zero one)
    (h10 : Γ ⊢[PRAAx] cell A one zero ≐ cell B one zero)
    (h11 : Γ ⊢[PRAAx] cell A one one ≐ cell B one one) :
    Γ ⊢[PRAAx] same A B two two := by
  unfold same SpreadMatrixTrace.row
  ipra_enter [hi,hj] with [h00,h01,h10,h11] using [subst_cell]
  ipra_rcases bit_of_lt_two hi as iz | io with [hj,h00,h01,h10,h11]
  · ipra_rcases bit_of_lt_two hj as jz | jo with [iz,h00,h01,h10,h11]
    · exact (cellc _ iz jz).eqTrans (h00.eqTrans (cellc _ iz jz).eqSymm)
    · exact (cellc _ iz jo).eqTrans (h01.eqTrans (cellc _ iz jo).eqSymm)
  · ipra_rcases bit_of_lt_two hj as jz | jo with [io,h00,h01,h10,h11]
    · exact (cellc _ io jz).eqTrans (h10.eqTrans (cellc _ io jz).eqSymm)
    · exact (cellc _ io jo).eqTrans (h11.eqTrans (cellc _ io jo).eqSymm)

private theorem l03 : Γ ⊢[PRAAx] lt (zero : PTm n) (succ two) := Order.lt_succ_of_le (zero_le two)
private theorem l13 : Γ ⊢[PRAAx] lt (one : PTm n) (succ two) := Order.lt_succ_of_le Common.one_le_two
private theorem l23 : Γ ⊢[PRAAx] lt (two : PTm n) (succ two) := le_refl (succ two)

theorem gram_cell3 (A a b : PTm n) (ha : Γ ⊢[PRAAx] lt a two) (hb : Γ ⊢[PRAAx] lt b two) :
    Γ ⊢[PRAAx] cell (gram A (succ two) two) a b ≐
      qadd (qadd (qadd qzero (qmul (point (cell A zero a)) (cell A zero b)))
        (qmul (point (cell A one a)) (cell A one b))) (qmul (point (cell A two a)) (cell A two b)) := by
  have t : ∀ r : PTm n, (Γ ⊢[PRAAx] lt r (succ two)) →
      (Γ ⊢[PRAAx] inst2 scalarBody r (scalarData (adjoint A (succ two) two) A a b) ≐
        qmul (point (cell A r a)) (cell A r b)) :=
    fun r hr => (scalar_body_at _ _ _ _ _).eqTrans
      (qmul_congr (adjoint_at A (succ two) two r a hr ha) (.eqRefl _))
  have e0 : Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum scalarBody one (scalarData (adjoint A (succ two) two) A a b) ≐
      qadd qzero (qmul (point (cell A zero a)) (cell A zero b)) :=
    (GaussianRationalFiniteSum.sum_succ scalarBody zero _).eqTrans
      (qadd_congr (GaussianRationalFiniteSum.sum_zero scalarBody _) (t zero l03))
  have e1 : Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum scalarBody two (scalarData (adjoint A (succ two) two) A a b) ≐
      qadd (qadd qzero (qmul (point (cell A zero a)) (cell A zero b)))
        (qmul (point (cell A one a)) (cell A one b)) :=
    (GaussianRationalFiniteSum.sum_succ scalarBody one _).eqTrans (qadd_congr e0 (t one l13))
  have e2 : Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum scalarBody (succ two) (scalarData (adjoint A (succ two) two) A a b) ≐
      qadd (qadd (qadd qzero (qmul (point (cell A zero a)) (cell A zero b)))
        (qmul (point (cell A one a)) (cell A one b))) (qmul (point (cell A two a)) (cell A two b)) :=
    (GaussianRationalFiniteSum.sum_succ scalarBody two _).eqTrans (qadd_congr e1 (t two l23))
  exact (right_map_cell (adjoint A (succ two) two) A two (succ two) two a b ha hb).eqTrans e2

theorem gram_value {A a b c0 c1 c2 d0 d1 d2 v : PTm n}
    (ha : Γ ⊢[PRAAx] lt a two) (hb : Γ ⊢[PRAAx] lt b two)
    (e0 : Γ ⊢[PRAAx] cell A zero a ≐ c0) (e1 : Γ ⊢[PRAAx] cell A one a ≐ c1)
    (e2 : Γ ⊢[PRAAx] cell A two a ≐ c2)
    (f0 : Γ ⊢[PRAAx] cell A zero b ≐ d0) (f1 : Γ ⊢[PRAAx] cell A one b ≐ d1)
    (f2 : Γ ⊢[PRAAx] cell A two b ≐ d2)
    (h : Γ ⊢[PRAAx] qadd (qadd (qadd qzero (qmul (point c0) d0)) (qmul (point c1) d1))
      (qmul (point c2) d2) ≐ v) :
    Γ ⊢[PRAAx] cell (gram A (succ two) two) a b ≐ v :=
  (gram_cell3 A a b ha hb).eqTrans ((qadd_congr (qadd_congr (qadd_congr (.eqRefl _)
    (qmul_congr (point_congr e0) f0)) (qmul_congr (point_congr e1) f1))
    (qmul_congr (point_congr e2) f2)).eqTrans h)

/-- The Gaussian integer `a + b i`. -/
def gi (a b : PTm n) : PTm n := ofGaussian (code (ZT.ofNat a) (ZT.ofNat b)) one

theorem subst_gi {m : ℕ} (σ : Fin n → PTm m) (a b : PTm n) :
    Syn.subst σ (gi a b) = gi (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [gi,subst_ofGaussian,subst_code,ZT.subst,ZT.ofNat,one,PTm.subst_succ,PTm.subst_zero]

theorem gi_congr {a a' b b' : PTm n} (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] gi a b ≐ gi a' b' := by
  ipra_congr (gi (var 0) (var 1) : PTm 2) with [ha, hb] using [subst_gi]

theorem natural_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] naturalPoint a ≐ naturalPoint b := by
  ipra_congr (naturalPoint (var 0) : PTm 1) with [h]

#print axioms same_of_cells
#print axioms gram_value
#print axioms gi_congr

end LeanProofs.IPRA.Analysis.GaussianSmallTables
