import IPRADerivations.Analysis.LinearAlgebra.DifferenceTensor.RationalDifferenceMatrix
import IPRADerivations.Analysis.LinearAlgebra.DifferenceTensor.SpreadRamifiedAxis
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowSampling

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

private theorem sampled (c z f Z N R p b j l : PTm n)
    (dim : Γ ⊢[PRAAx] R*Z*N ≐ c*pw (succ z) f)
    (hp : Γ ⊢[PRAAx] lt p R) (hb : Γ ⊢[PRAAx] lt b N) (hl : Γ ⊢[PRAAx] lt l Z)
    (hj : Γ ⊢[PRAAx] lt j (c*pw z f)) :
    let m := c*pw (succ z) f
    let k := c*pw z f
    let B := selector address m Z (key Z N p b zero)
    let x := tensor c z f (unitVector k j)
    Γ ⊢[PRAAx] represents (cell (matMul B (rational c z f) Z m k) l j)
      (body.val l (key Z N p b x)) one := by
  intro m k B x
  have h := lt_congr (.eqRefl _) dim (Order.mul_add_lt_mul (Order.mul_add_lt_mul hp hl) hb)
  have pos := locate (Γ := Γ) Z N p b l
  have eq := sample_at address (rational c z f) m k Z _ l j hl hj
    (lt_congr pos.eqSymm (.eqRefl _) h)
  have v := (cell_congr (.eqRefl (rational c z f)) pos (.eqRefl j)).eqTrans
    (signed_entry c z f _ j h hj)
  apply represents_of_rationalEq (rationalEq_trans eq (rationalEq_of_eq v))
  have norm := normalize_preserves_value (Γ := Γ) (basis c z f (index Z N p b l) j) one (le_refl one)
  apply ZT.derive
  rw [ZT.toZ_mul,ZT.toZ_mul,body_at]
  simpa only [represents,ZT.toZ_mul,basis,x,k] using ZT.toZ_eq norm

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
  refine rationalEq_trans (total_at address body _ m k Z (key Z N p b zero)
    (key Z N p b x) i j one hi hj (le_refl one) ?_) ?_
  · unfold x k m
    ipra_enter [hl] with [dim,hp,hb,hj] using
      [subst_key,subst_represents,subst_val,subst_tensor,subst_unitVector,subst_matMul,
        subst_selector,subst_rational,GaussianPolynomialDeterminantTerms.subst_cell]
    exact sampled _ _ _ _ _ _ _ _ _ _ dim hp hb hl hj
  · have line := read Z N R p b x h hp hb
    have val : Γ ⊢[PRAAx] normalize (trace Z N p b x) one ≐ RationalGaussianEmbedding.scalarZero :=
      (normalize_integer _ (ZT.natLit 0) _ (le_refl one) (by ipra_lc ZT.toZ_eq line)).eqTrans
        (normalize_integer (ZT.ofNat zero) (ZT.natLit 0) _ (le_refl one) (by ipra_lc)).eqSymm
    exact rationalEq_of_eq (val.eqTrans (zeroMat_at one k i j hi hj).eqSymm)

theorem incidence_zero (c z f a p b : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z) (ha : Γ ⊢[PRAAx] lt a f)
    (hp : Γ ⊢[PRAAx] lt p (pw (succ z) (monus f (succ a))))
    (hb : Γ ⊢[PRAAx] lt b (c*pw (succ z) a)) :
    let m := c*pw (succ z) f
    let k := c*pw z f
    let B := incidence (succ z) (c*pw (succ z) a) p b m
    Γ ⊢[PRAAx] matEq (matMul B (rational c z f) one m k) (zeroMat one k) one k := by
  have dim : Γ ⊢[PRAAx] pw (succ z) (monus f (succ a))*succ z*(c*pw (succ z) a) ≐ c*pw (succ z) f := by
    suffices Γ ⊢[PRAAx] pw (succ z) (monus f (succ a))*succ z*(c*pw (succ z) a) ≐
        c*pw (succ z) (succ a + monus f (succ a)) by
      ipra_rw [← eq_add_of_le ha] at this
      exact this
    ipra_rw [pw_add,pw_succ]
    ipra_ring
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [dim,hp,hb,hc,hz,ha] using
    [subst_incidence,subst_matMul,subst_rational,subst_zeroMat,subst_rationalEq,
      GaussianPolynomialDeterminantTerms.subst_cell]
  exact line_entry_zero _ _ _ _ _ _ _ _ _ _ dim hp hb hi hj (axis _ _ _ _ _ hc hz ha)

#print axioms incidence_zero

end LeanProofs.IPRA.Analysis.SpreadRamifiedTrace
