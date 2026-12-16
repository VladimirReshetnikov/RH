import IPRADerivations.Analysis.LinearAlgebra.DifferenceTensor.RationalDifferenceMatrix
import IPRADerivations.Analysis.LinearAlgebra.DifferenceTensor.SpreadRamifiedAxis
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnDenominator

/-! # Line sums as matrix relations on the rational difference basis

For every grid line the explicit row of the incidence matrix
annihilates all difference columns. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7600

namespace LeanProofs.IPRA.Analysis.SpreadRamifiedTrace

open_ipra
open GaussianPolynomialDeterminantTerms (cell)
open RationalRowSampling (selector total sample_at total_at subst_selector)
open RationalColumnDenominator (column subst_column at_row)
open RationalSupMetric (coordinate subst_coordinate)
open RationalArithmetic (represents subst_represents)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalIntegerNormalization (normalize normalize_integer normalize_preserves_value)
open RationalMatrixAlgebra
open RationalBlockTriangular (zeroMat subst_zeroMat zeroMat_at)
open SpreadTensorMatrix (rational signed_entry subst_rational)
open SpreadRamifiedTensor (basis tensor unitVector subst_tensor subst_unitVector subst_val)
open private represents_of_rationalEq from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def address : PTm 2 :=
  let x := var 1
  index (fstT (fstT x)) (sndT (fstT x)) (fstT (fstT (sndT x))) (sndT (fstT (sndT x))) (var 0)

def incidence (Z N p b m : PTm n) := total address m Z (key Z N p b zero)

ipra_subst incidence [RationalRowSampling.subst_total]

private theorem locate (Z N p b l : PTm n) :
    Γ ⊢[PRAAx] inst2 address l (key Z N p b zero) ≐ index Z N p b l := by
  ipra_eval [address,key,subst_index]

theorem unpack_coordinate (x i : PTm n) : SpreadRamifiedArray.unpack.val i x = coordinate x i := by
  simp only [SpreadRamifiedArray.unpack,ZB.val,coordinate,inst2,subst_fstT,subst_sndT,
    Foundations.MasterCertificate.subst_entry]
  rfl

private theorem sampled (Y m k Z N R p b j l x D : PTm n)
    (dim : Γ ⊢[PRAAx] R*Z*N ≐ m)
    (hp : Γ ⊢[PRAAx] lt p R) (hb : Γ ⊢[PRAAx] lt b N) (hl : Γ ⊢[PRAAx] lt l Z)
    (hj : Γ ⊢[PRAAx] lt j k) (col : Γ ⊢[PRAAx] column Y m j x D) :
    let B := selector address m Z (key Z N p b zero)
    Γ ⊢[PRAAx] represents (cell (matMul B Y Z m k) l j)
      (body.val l (key Z N p b x)) D := by
  have h := lt_congr (.eqRefl _) dim (Order.mul_add_lt_mul (Order.mul_add_lt_mul hp hl) hb)
  have pos := locate (Γ := Γ) Z N p b l
  have eq := sample_at address Y m k Z _ l j hl hj (lt_congr pos.eqSymm (.eqRefl _) h)
  apply represents_of_rationalEq (rationalEq_trans eq
    (rationalEq_of_eq (cell_congr (.eqRefl _) pos (.eqRefl _))))
  exact GaussianRationalHorner.scalar_congr (.eqRefl _)
    (ZT.derive (by rw [body_at,unpack_coordinate])) (.eqRefl _) (at_row col h)

theorem incidence_entry (Y m k Z N R p b i j x D : PTm n)
    (dim : Γ ⊢[PRAAx] R*Z*N ≐ m)
    (hp : Γ ⊢[PRAAx] lt p R) (hb : Γ ⊢[PRAAx] lt b N)
    (hi : Γ ⊢[PRAAx] lt i one) (hj : Γ ⊢[PRAAx] lt j k)
    (hd : Γ ⊢[PRAAx] le one D) (col : Γ ⊢[PRAAx] column Y m j x D) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul (incidence Z N p b m) Y one m k) i j)
      (normalize (trace Z N p b x) D) := by
  apply total_at address body Y m k Z (key Z N p b zero) (key Z N p b x) i j D hi hj hd
  ipra_enter [hl] with [dim,hp,hb,hj,col] using
    [subst_key,subst_represents,subst_val,subst_column,subst_matMul,
      subst_selector,GaussianPolynomialDeterminantTerms.subst_cell]
  exact sampled _ _ _ _ _ _ _ _ _ _ _ _ dim hp hb hl hj col

theorem basis_column (c z f j : PTm n) (hj : Γ ⊢[PRAAx] lt j (c*pw z f)) :
    Γ ⊢[PRAAx] column (rational c z f) (c*pw (succ z) f) j
      (tensor c z f (unitVector (c*pw z f) j)) one := by
  unfold column
  ipra_enter [hi] with [hj] using [subst_represents,subst_coordinate,subst_rational,
    subst_tensor,subst_unitVector,GaussianPolynomialDeterminantTerms.subst_cell]
  rw [← unpack_coordinate]
  exact GaussianRationalHorner.scalar_congr (signed_entry _ _ _ _ _ hi hj).eqSymm
    (.eqRefl _) (.eqRefl _) (normalize_preserves_value _ _ (le_refl one))

private theorem line_entry_zero (c z f Z N R p b i j : PTm n)
    (dim : Γ ⊢[PRAAx] R*Z*N ≐ c*pw (succ z) f)
    (hp : Γ ⊢[PRAAx] lt p R) (hb : Γ ⊢[PRAAx] lt b N)
    (hi : Γ ⊢[PRAAx] lt i one) (hj : Γ ⊢[PRAAx] lt j (c*pw z f))
    (h : Γ ⊢[PRAAx] vanishes Z N R (tensor c z f (unitVector (c*pw z f) j))) :
    let m := c*pw (succ z) f
    let k := c*pw z f
    Γ ⊢[PRAAx] rationalEq
      (cell (matMul (incidence Z N p b m) (rational c z f) one m k) i j)
      (cell (zeroMat one k) i j) := by
  intro m k
  let x := tensor c z f (unitVector k j)
  refine rationalEq_trans (incidence_entry _ m k Z N R p b i j x one dim hp hb hi hj
    (le_refl one) (basis_column c z f j hj)) ?_
  · have line := read Z N R p b x h hp hb
    have val : Γ ⊢[PRAAx] normalize (trace Z N p b x) one ≐ RationalGaussianEmbedding.scalarZero :=
      (normalize_integer _ (ZT.natLit 0) _ (le_refl one) (by ipra_lc ZT.toZ_eq line)).eqTrans
        (normalize_integer (ZT.ofNat zero) (ZT.natLit 0) _ (le_refl one) (by ipra_lc)).eqSymm
    exact rationalEq_of_eq (val.eqTrans (zeroMat_at one k i j hi hj).eqSymm)

theorem axis_size (c z f a : PTm n) (ha : Γ ⊢[PRAAx] lt a f) :
    Γ ⊢[PRAAx] pw (succ z) (monus f (succ a))*succ z*(c*pw (succ z) a) ≐ c*pw (succ z) f := by
  suffices Γ ⊢[PRAAx] pw (succ z) (monus f (succ a))*succ z*(c*pw (succ z) a) ≐
      c*pw (succ z) (succ a + monus f (succ a)) by
    ipra_rw [← eq_add_of_le ha] at this
    exact this
  ipra_rw [pw_add,pw_succ]
  ipra_ring

theorem incidence_zero (c z f a p b : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z) (ha : Γ ⊢[PRAAx] lt a f)
    (hp : Γ ⊢[PRAAx] lt p (pw (succ z) (monus f (succ a))))
    (hb : Γ ⊢[PRAAx] lt b (c*pw (succ z) a)) :
    let m := c*pw (succ z) f
    let k := c*pw z f
    let B := incidence (succ z) (c*pw (succ z) a) p b m
    Γ ⊢[PRAAx] matEq (matMul B (rational c z f) one m k) (zeroMat one k) one k := by
  have dim := axis_size c z f a ha
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [dim,hp,hb,hc,hz,ha] using
    [subst_incidence,subst_matMul,subst_rational,subst_zeroMat,subst_rationalEq,
      GaussianPolynomialDeterminantTerms.subst_cell]
  exact line_entry_zero _ _ _ _ _ _ _ _ _ _ dim hp hb hi hj (axis _ _ _ _ _ hc hz ha)

#print axioms incidence_zero

end LeanProofs.IPRA.Analysis.SpreadRamifiedTrace
