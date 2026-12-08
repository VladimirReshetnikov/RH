import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionSemiRaising
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalFubini
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalMatrixFiniteSums

/-!
# A finite sum of derivations `c_a · x_{l'_a} ∂/∂x_{l_a}` and its Leibniz rule

A family of `K` elementary derivations is given by three term programs in an index `a` and a
parameter `y`: the Gaussian scalar `c_a = inst2 cB a y`, the label `l_a = inst2 lB a y` of the
differentiated variable and the shift `δ_a = inst2 dB a y` of the degree (`b ^ l_a - b ^ l'_a`). The
column-raising derivation `Σ_a x_{a,k} ∂/∂x_{a,k+1}` over the rows of one colour is the family with
`c_a` the indicator of the colour, `l_a = pairT a (k + 1)` and
`δ_a = b ^ pairT a (k + 1) - b ^ pairT a k`.

Definitions, for arbitrary terms:

* `raisingSum cB lB dB C N b y K d = Σ_{a < K} c_a · digitScalar b l_a (d + δ_a) · C[d + δ_a]`, the
  coefficient of degree `d` of the derivation applied to the buffer `C` of horizon `N`;
* `derivedRow cB lB dB C N b y K`, the buffer of horizon `N` with these coefficients
  (`derived_row_coefficient`, at every degree);
* `productSum cB lB dB P Q N M b y K d`, the same sum with the Cauchy sum
  `degreeConvolution P Q N M` in place of the coefficient reader of `C`: the coefficient of degree
  `d` of the derivation applied to the product of `P` and `Q`.

`derivation_convolution` (the Leibniz rule): at a positive radix `b`, if `δ_a ≤ b ^ l_a` for every
`a < K` (`shiftsBelow`) and the digit hypothesis `digitSplits P Q N M b l_a (d + δ_a)` of
`SourceCoefficientReductionSemiEuler` holds for every `a < K` (`familySplits`), then

    productSum … P Q N M b y K d =
      degreeConvolution (derivedRow … P N b y K) Q N M d + degreeConvolution P (derivedRow … Q M b y K) N M d.

The statement is for arbitrary terms in an arbitrary context and arbitrary programs `cB`, `lB`,
`dB`. The two hypotheses are bounded formulas; they are not proved here for any family.

The proof applies the product rule of one derivation
(`SourceCoefficientReductionSemiRaising.raise_convolution`) to every `a`, exchanges the sum over `a`
with the Cauchy sum (`GaussianRationalFubini.fubini`) and takes the factor that does not depend on
`a` out of the inner sum.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSemiDerivation

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero qadd qmul subst_qzero)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_left qmul_zero_right)
open LeanProofs.IPRA.Analysis.GaussianRationalLowCoefficientConvolution
  (exponentCoefficient subst_exponentCoefficient exponent_inside exponent_outside data subst_data)
open LeanProofs.IPRA.Analysis.GaussianRationalDegreeConvolution
  (degreeTerm subst_degreeTerm degreeConvolution subst_degreeConvolution)
open LeanProofs.IPRA.Analysis.GaussianReciprocalHorner (qmul_associative)
open LeanProofs.IPRA.Analysis.GaussianRationalPowerAlgebra (qmul_commutative)
open LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum (termsEqual multiplyBody multiply_body_at)
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums (zeroTerms sum_zero_of_terms)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open SourceCoefficientReductionSemiEuler
  (digitScalar subst_digitScalar eulerCoefficient subst_eulerCoefficient digitSplits subst_digitSplits)
open SourceCoefficientReductionSemiRaising (raiseRow subst_raiseRow raise_row_coefficient raise_convolution)

open private degreeBody degree_body_at term_inside term_after from
  IPRADerivations.Analysis.Polynomials.Products.Convolution.GaussianRationalDegreeConvolution

variable {n : ℕ} {Γ : List (Fm PTm n)} (cB lB dB : PTm 2)

/-! ## Scalars -/

private theorem scale_right (c e w : PTm n) : Γ ⊢[PRAAx] qmul c (qmul e w) ≐ qmul w (qmul c e) :=
  (qmul_associative c e w).eqSymm.eqTrans (qmul_commutative (qmul c e) w)

private theorem scale_left (c u e : PTm n) : Γ ⊢[PRAAx] qmul c (qmul u e) ≐ qmul u (qmul c e) :=
  (qmul_associative c u e).eqSymm.eqTrans
    ((qmul_congr (qmul_commutative c u) (.eqRefl e)).eqTrans (qmul_associative u c e))

/-! ## The factor of a Cauchy summand that does not depend on one of the buffers -/

/-- The right factor of the summand `i` of the Cauchy sum at `d`: the coefficient of `Q` at `d - i`
if `i ≤ d`, and zero otherwise. -/
def rightWeight (Q M d i : PTm n) : PTm n :=
  RationalArithmetic.select (Signum.sg (monus (succ d) i)) qzero (exponentCoefficient Q M (monus d i))

/-- The left factor of the summand `i` of the Cauchy sum at `d`: the entry of `P` for the degree
`i` if `i ≤ d`, and zero otherwise. -/
def leftWeight (P N d i : PTm n) : PTm n :=
  RationalArithmetic.select (Signum.sg (monus (succ d) i)) qzero (entry P (monus N i))

ipra_subst rightWeight [RationalArithmetic.subst_select, Signum.sg, PTm.subst_monus, ConciseIPRA.PTm.subst_succ,
  ConciseIPRA.PTm.subst_zero, subst_qzero, subst_exponentCoefficient]
ipra_subst leftWeight [RationalArithmetic.subst_select, Signum.sg, PTm.subst_monus, ConciseIPRA.PTm.subst_succ,
  ConciseIPRA.PTm.subst_zero, subst_qzero, subst_entry]

theorem term_right_weight (X Q N M d i : PTm n) (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] degreeTerm X Q N M d i ≐ qmul (exponentCoefficient X N i) (rightWeight Q M d i) := by
  refine .orE (lt_or_le d i) ?_ ?_
  · exact (term_after X Q N M d i Prf.hyp0).eqTrans
      ((qmul_congr (.eqRefl _)
        (RationalArithmetic.select_zero _ _ _ (AnalyticNumberTheory.Totatives.sg_le Prf.hyp0))).eqTrans
        (qmul_zero_right _)).eqSymm
  · exact (term_inside X Q N M d i Prf.hyp0).eqTrans
      (qmul_congr (exponent_inside X N i hi.wk).eqSymm
        (RationalArithmetic.select_one _ _ _
          (AnalyticNumberTheory.Totatives.sg_lt ((succ_monus_succ _ _).eqTrans Prf.hyp0))).eqSymm)

theorem term_left_weight (P Y N M d i : PTm n) :
    Γ ⊢[PRAAx] degreeTerm P Y N M d i ≐ qmul (leftWeight P N d i) (exponentCoefficient Y M (monus d i)) := by
  refine .orE (lt_or_le d i) ?_ ?_
  · exact (term_after P Y N M d i Prf.hyp0).eqTrans
      ((qmul_congr (RationalArithmetic.select_zero _ _ _ (AnalyticNumberTheory.Totatives.sg_le Prf.hyp0))
        (.eqRefl _)).eqTrans (qmul_zero_left _)).eqSymm
  · exact (term_inside P Y N M d i Prf.hyp0).eqTrans
      (qmul_congr (RationalArithmetic.select_one _ _ _
        (AnalyticNumberTheory.Totatives.sg_lt ((succ_monus_succ _ _).eqTrans Prf.hyp0))).eqSymm (.eqRefl _))

/-! ## The derivation on a buffer -/

/-- The summand of the row `a`: `c_a` times the coefficient of `x_{l_a} ∂/∂x_{l_a} C` at
`d + δ_a`. -/
def raisingTerm (C N b y d a : PTm n) : PTm n :=
  qmul (inst2 cB a y) (eulerCoefficient C N b (inst2 lB a y) (d + inst2 dB a y))

ipra_subst raisingTerm [GaussianRationalHorner.subst_qmul, subst_eulerCoefficient, PTm.subst_add]

/-- The data of `raisingSum`. -/
def raisingData (C N b y d : PTm n) : PTm n := pairT C (pairT N (pairT b (pairT y d)))

ipra_subst raisingData [subst_pairT]

/-- The summand program of `raisingSum`. -/
def raisingBody : PTm 2 :=
  raisingTerm cB lB dB (fstT (var 1)) (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1))))
    (fstT (sndT (sndT (sndT (var 1))))) (sndT (sndT (sndT (sndT (var 1))))) (var 0)

theorem raising_body_at (C N b y d a : PTm n) :
    Γ ⊢[PRAAx] inst2 (raisingBody cB lB dB) a (raisingData C N b y d) ≐ raisingTerm cB lB dB C N b y d a := by
  simp only [raisingBody, raisingData, inst2, subst_raisingTerm, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have t1 := snd_pair (Γ := Γ) C (pairT N (pairT b (pairT y d)))
  have t2 := t1.sndE
  have t3 := t2.sndE
  ipra_congr (raisingTerm cB lB dB (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [fst_pair C (pairT N (pairT b (pairT y d))), t1.fstE, t2.fstE, t3.fstE, t3.sndE, .eqRefl a]
    using [subst_raisingTerm]

/-- The coefficient of degree `d` of the derivation applied to the buffer `C` of horizon `N`. -/
def raisingSum (C N b y K d : PTm n) : PTm n :=
  GaussianRationalFiniteSum.sum (raisingBody cB lB dB) K (raisingData C N b y d)

ipra_subst raisingSum [GaussianRationalFiniteSum.subst_sum, subst_raisingData]

theorem raising_sum_congr (C N b y K : PTm n) {d d' : PTm n} (h : Γ ⊢[PRAAx] d ≐ d') :
    Γ ⊢[PRAAx] raisingSum cB lB dB C N b y K d ≐ raisingSum cB lB dB C N b y K d' := by
  ipra_congr (raisingSum cB lB dB (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [.eqRefl C, .eqRefl N, .eqRefl b, .eqRefl y, .eqRefl K, h] using [subst_raisingSum]

/-- Above the horizon every summand is zero. -/
theorem raising_term_outside (C N b y d a : PTm n) (h : Γ ⊢[PRAAx] lt N d) :
    Γ ⊢[PRAAx] raisingTerm cB lB dB C N b y d a ≐ qzero := by
  unfold raisingTerm eulerCoefficient
  exact (qmul_congr (.eqRefl _)
    ((qmul_congr (.eqRefl _)
      (exponent_outside C N _ (lt_of_lt_of_le h (le_add_right d (inst2 dB a y))))).eqTrans
      (qmul_zero_right _))).eqTrans (qmul_zero_right _)

/-- Above the horizon the derivation has no coefficient. -/
theorem raising_sum_outside (C N b y K d : PTm n) (h : Γ ⊢[PRAAx] lt N d) :
    Γ ⊢[PRAAx] raisingSum cB lB dB C N b y K d ≐ qzero := by
  refine sum_zero_of_terms _ _ _ ?_
  unfold zeroTerms
  ipra_enter [ha] with [h] using [subst_raisingData, subst_lt]
  exact (raising_body_at cB lB dB _ _ _ _ _ (var 0)).eqTrans
    (raising_term_outside cB lB dB _ _ _ _ _ (var 0) h)

/-! ## The buffer of the derivation -/

/-- The data of `derivedRow`. -/
def derivedData (C N b y K : PTm n) : PTm n := pairT C (pairT N (pairT b (pairT y K)))

ipra_subst derivedData [subst_pairT]

/-- The entry program of `derivedRow`: the entry `j` is the coefficient of degree `N - j`. -/
def derivedBody : PTm 2 :=
  raisingSum cB lB dB (fstT (var 1)) (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1))))
    (fstT (sndT (sndT (sndT (var 1))))) (sndT (sndT (sndT (sndT (var 1)))))
    (monus (fstT (sndT (var 1))) (var 0))

/-- The buffer of horizon `N` of the derivation applied to the buffer `C` of horizon `N`. -/
def derivedRow (C N b y K : PTm n) : PTm n :=
  sequence (derivedBody cB lB dB) (succ N) (derivedData C N b y K)

ipra_subst derivedRow [subst_sequence, subst_derivedData, ConciseIPRA.PTm.subst_succ]

theorem derived_body_at (C N b y K j : PTm n) :
    Γ ⊢[PRAAx] inst2 (derivedBody cB lB dB) j (derivedData C N b y K) ≐
      raisingSum cB lB dB C N b y K (monus N j) := by
  simp only [derivedBody, derivedData, inst2, subst_raisingSum, subst_fstT, subst_sndT, PTm.subst_monus,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have t1 := snd_pair (Γ := Γ) C (pairT N (pairT b (pairT y K)))
  have t2 := t1.sndE
  have t3 := t2.sndE
  ipra_congr (raisingSum cB lB dB (var 0) (var 1) (var 2) (var 3) (var 4) (monus (var 1) (var 5)) : PTm 6)
    with [fst_pair C (pairT N (pairT b (pairT y K))), t1.fstE, t2.fstE, t3.fstE, t3.sndE, .eqRefl j]
    using [subst_raisingSum, PTm.subst_monus]

/-- The coefficient of degree `e` of `derivedRow` is the derivation sum at `e`, at every degree. -/
theorem derived_row_coefficient (C N b y K e : PTm n) :
    Γ ⊢[PRAAx] exponentCoefficient (derivedRow cB lB dB C N b y K) N e ≐ raisingSum cB lB dB C N b y K e := by
  refine .orE (lt_or_le N e) ?_ ?_
  · exact (exponent_outside _ _ _ Prf.hyp0).eqTrans (raising_sum_outside cB lB dB C N b y K e Prf.hyp0).eqSymm
  · have he : le e N :: Γ ⊢[PRAAx] le e N := Prf.hyp0
    have h := Order.lt_succ_of_le (Common.monus_le_self (Γ := le e N :: Γ) N e)
    exact (exponent_inside _ _ _ he).eqTrans
      ((sequence_decode (derivedBody cB lB dB) h (x := derivedData C N b y K)).eqTrans
        ((derived_body_at cB lB dB C N b y K _).eqTrans
          (raising_sum_congr cB lB dB C N b y K (Common.monus_monus_of_le he))))

/-! ## The hypotheses on the family -/

/-- For every `a < K` the shift `δ_a` is at most `b ^ l_a`. -/
def shiftsBelow (b y K : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift K) ⟶
    le (inst2 dB (var 0) (Syn.shift y)) (pw (Syn.shift b) (inst2 lB (var 0) (Syn.shift y))))

ipra_subst shiftsBelow [subst_up_shift', subst_lt, subst_le, pw, subst_ap2, Syn.subst_shift, Syn.shift_subst]

theorem shifts_below_at (b y K a : PTm n) (h : Γ ⊢[PRAAx] shiftsBelow lB dB b y K) (ha : Γ ⊢[PRAAx] lt a K) :
    Γ ⊢[PRAAx] le (inst2 dB a y) (pw b (inst2 lB a y)) := by
  ipra_elim h at a with [ha] using [shiftsBelow, pw, subst_ap2]

/-- For every `a < K` the digit hypothesis of the product rule holds for the label `l_a` at the
degree `d + δ_a`. -/
def familySplits (P Q N M b y K d : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift K) ⟶
    digitSplits (Syn.shift P) (Syn.shift Q) (Syn.shift N) (Syn.shift M) (Syn.shift b)
      (inst2 lB (var 0) (Syn.shift y)) (Syn.shift d + inst2 dB (var 0) (Syn.shift y)))

ipra_subst familySplits [subst_up_shift', subst_lt, subst_digitSplits, PTm.subst_add, Syn.subst_shift,
  Syn.shift_subst]

theorem family_splits_at (P Q N M b y K d a : PTm n) (h : Γ ⊢[PRAAx] familySplits lB dB P Q N M b y K d)
    (ha : Γ ⊢[PRAAx] lt a K) :
    Γ ⊢[PRAAx] digitSplits P Q N M b (inst2 lB a y) (d + inst2 dB a y) := by
  ipra_elim h at a with [ha] using [familySplits, subst_digitSplits, PTm.subst_add]

/-! ## The derivation on a Cauchy sum, and the cells of the two double sums -/

/-- The summand of the row `a` for the product: `c_a` times the digit scalar times the Cauchy sum,
at `d + δ_a`. -/
def productTerm (P Q N M b y d a : PTm n) : PTm n :=
  qmul (inst2 cB a y)
    (qmul (digitScalar b (inst2 lB a y) (d + inst2 dB a y)) (degreeConvolution P Q N M (d + inst2 dB a y)))

/-- `c_a` times the summand `i` of the Cauchy sum of the derivative of `P` in the row `a` and `Q`. -/
def leftCell (P Q N M b y d a i : PTm n) : PTm n :=
  qmul (inst2 cB a y) (degreeTerm (raiseRow P N b (inst2 lB a y) (inst2 dB a y)) Q N M d i)

/-- `c_a` times the summand `i` of the Cauchy sum of `P` and the derivative of `Q` in the row `a`. -/
def rightCell (P Q N M b y d a i : PTm n) : PTm n :=
  qmul (inst2 cB a y) (degreeTerm P (raiseRow Q M b (inst2 lB a y) (inst2 dB a y)) N M d i)

ipra_subst productTerm [GaussianRationalHorner.subst_qmul, subst_digitScalar, subst_degreeConvolution,
  PTm.subst_add]
ipra_subst leftCell [GaussianRationalHorner.subst_qmul, subst_degreeTerm, subst_raiseRow]
ipra_subst rightCell [GaussianRationalHorner.subst_qmul, subst_degreeTerm, subst_raiseRow]

/-- The data of the sums over the product. -/
def productData (P Q N M b y d : PTm n) : PTm n :=
  pairT P (pairT Q (pairT N (pairT M (pairT b (pairT y d)))))

ipra_subst productData [subst_pairT]

/-- The summand program of `productSum`. -/
def productBody : PTm 2 :=
  productTerm cB lB dB (fstT (var 1)) (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1))))
    (fstT (sndT (sndT (sndT (var 1))))) (fstT (sndT (sndT (sndT (sndT (var 1))))))
    (fstT (sndT (sndT (sndT (sndT (sndT (var 1))))))) (sndT (sndT (sndT (sndT (sndT (sndT (var 1)))))))
    (var 0)

/-- The cell program of the double sum for the left factor: the row index is `a`, the column index
is the split `i`. -/
def leftCellBody : PTm 3 :=
  leftCell cB lB dB (fstT (var 2)) (fstT (sndT (var 2))) (fstT (sndT (sndT (var 2))))
    (fstT (sndT (sndT (sndT (var 2))))) (fstT (sndT (sndT (sndT (sndT (var 2))))))
    (fstT (sndT (sndT (sndT (sndT (sndT (var 2))))))) (sndT (sndT (sndT (sndT (sndT (sndT (var 2)))))))
    (var 0) (var 1)

/-- The cell program of the double sum for the right factor. -/
def rightCellBody : PTm 3 :=
  rightCell cB lB dB (fstT (var 2)) (fstT (sndT (var 2))) (fstT (sndT (sndT (var 2))))
    (fstT (sndT (sndT (sndT (var 2))))) (fstT (sndT (sndT (sndT (sndT (var 2))))))
    (fstT (sndT (sndT (sndT (sndT (sndT (var 2))))))) (sndT (sndT (sndT (sndT (sndT (sndT (var 2)))))))
    (var 0) (var 1)

theorem product_body_at (P Q N M b y d a : PTm n) :
    Γ ⊢[PRAAx] inst2 (productBody cB lB dB) a (productData P Q N M b y d) ≐
      productTerm cB lB dB P Q N M b y d a := by
  simp only [productBody, productData, inst2, subst_productTerm, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have t1 := snd_pair (Γ := Γ) P (pairT Q (pairT N (pairT M (pairT b (pairT y d)))))
  have t2 := t1.sndE
  have t3 := t2.sndE
  have t4 := t3.sndE
  have t5 := t4.sndE
  ipra_congr (productTerm cB lB dB (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
    with [fst_pair P (pairT Q (pairT N (pairT M (pairT b (pairT y d))))), t1.fstE, t2.fstE, t3.fstE, t4.fstE,
      t5.fstE, t5.sndE, .eqRefl a]
    using [subst_productTerm]

theorem left_cell_at (P Q N M b y d a i : PTm n) :
    Γ ⊢[PRAAx] inst3 (leftCellBody cB lB dB) a i (productData P Q N M b y d) ≐
      leftCell cB lB dB P Q N M b y d a i := by
  simp only [leftCellBody, productData, inst3, subst_leftCell, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have t1 := snd_pair (Γ := Γ) P (pairT Q (pairT N (pairT M (pairT b (pairT y d)))))
  have t2 := t1.sndE
  have t3 := t2.sndE
  have t4 := t3.sndE
  have t5 := t4.sndE
  ipra_congr (leftCell cB lB dB (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) : PTm 9)
    with [fst_pair P (pairT Q (pairT N (pairT M (pairT b (pairT y d))))), t1.fstE, t2.fstE, t3.fstE, t4.fstE,
      t5.fstE, t5.sndE, .eqRefl a, .eqRefl i]
    using [subst_leftCell]

theorem right_cell_at (P Q N M b y d a i : PTm n) :
    Γ ⊢[PRAAx] inst3 (rightCellBody cB lB dB) a i (productData P Q N M b y d) ≐
      rightCell cB lB dB P Q N M b y d a i := by
  simp only [rightCellBody, productData, inst3, subst_rightCell, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have t1 := snd_pair (Γ := Γ) P (pairT Q (pairT N (pairT M (pairT b (pairT y d)))))
  have t2 := t1.sndE
  have t3 := t2.sndE
  have t4 := t3.sndE
  have t5 := t4.sndE
  ipra_congr (rightCell cB lB dB (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) : PTm 9)
    with [fst_pair P (pairT Q (pairT N (pairT M (pairT b (pairT y d))))), t1.fstE, t2.fstE, t3.fstE, t4.fstE,
      t5.fstE, t5.sndE, .eqRefl a, .eqRefl i]
    using [subst_rightCell]

/-- The coefficient of degree `d` of the derivation applied to the product of `P` and `Q`. -/
def productSum (P Q N M b y K d : PTm n) : PTm n :=
  GaussianRationalFiniteSum.sum (productBody cB lB dB) K (productData P Q N M b y d)

ipra_subst productSum [GaussianRationalFiniteSum.subst_sum, subst_productData]

/-! ## The rows of the two double sums -/

private theorem left_row_term (P Q N M b y d a i : PTm n) :
    Γ ⊢[PRAAx] inst2 (multiplyBody degreeBody) i
        (pairT (inst2 cB a y) (data (raiseRow P N b (inst2 lB a y) (inst2 dB a y)) Q N M d)) ≐
      inst3 (leftCellBody cB lB dB) (fstT (pairT a (productData P Q N M b y d))) i
        (sndT (pairT a (productData P Q N M b y d))) := by
  rw [← GaussianRationalFubini.row_body_at]
  exact (multiply_body_at degreeBody _ i _).eqTrans
    ((qmul_congr (.eqRefl _) (degree_body_at _ Q N M d i)).eqTrans
      ((GaussianRationalFubini.row_entry (leftCellBody cB lB dB) a i _).eqTrans (left_cell_at cB lB dB P Q N M b y d a i)).eqSymm)

private theorem right_row_term (P Q N M b y d a i : PTm n) :
    Γ ⊢[PRAAx] inst2 (multiplyBody degreeBody) i
        (pairT (inst2 cB a y) (data P (raiseRow Q M b (inst2 lB a y) (inst2 dB a y)) N M d)) ≐
      inst3 (rightCellBody cB lB dB) (fstT (pairT a (productData P Q N M b y d))) i
        (sndT (pairT a (productData P Q N M b y d))) := by
  rw [← GaussianRationalFubini.row_body_at]
  exact (multiply_body_at degreeBody _ i _).eqTrans
    ((qmul_congr (.eqRefl _) (degree_body_at P _ N M d i)).eqTrans
      ((GaussianRationalFubini.row_entry (rightCellBody cB lB dB) a i _).eqTrans (right_cell_at cB lB dB P Q N M b y d a i)).eqSymm)

/-- `c_a` times the Cauchy sum of the derivative of `P` in the row `a` and `Q` is the row `a` of
the double sum for the left factor. -/
theorem left_row (P Q N M b y d a : PTm n) :
    Γ ⊢[PRAAx] qmul (inst2 cB a y)
        (degreeConvolution (raiseRow P N b (inst2 lB a y) (inst2 dB a y)) Q N M d) ≐
      GaussianRationalFubini.row (leftCellBody cB lB dB) a (succ N) (productData P Q N M b y d) := by
  have terms : Γ ⊢[PRAAx] termsEqual (multiplyBody degreeBody) (GaussianRationalFubini.rowBody (leftCellBody cB lB dB)) (succ N)
      (pairT (inst2 cB a y) (data (raiseRow P N b (inst2 lB a y) (inst2 dB a y)) Q N M d))
      (pairT a (productData P Q N M b y d)) := by
    unfold termsEqual
    ipra_enter [hi] using [subst_data, subst_pairT, subst_raiseRow, subst_productData,
      ConciseIPRA.PTm.subst_succ]
    exact left_row_term cB lB dB (Syn.shift P) (Syn.shift Q) (Syn.shift N) (Syn.shift M) (Syn.shift b)
      (Syn.shift y) (Syn.shift d) (Syn.shift a) (var 0)
  exact (GaussianRationalFiniteSum.sum_multiply degreeBody _ (succ N) _).eqSymm.eqTrans
    (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ terms)

/-- The same for the right factor. -/
theorem right_row (P Q N M b y d a : PTm n) :
    Γ ⊢[PRAAx] qmul (inst2 cB a y)
        (degreeConvolution P (raiseRow Q M b (inst2 lB a y) (inst2 dB a y)) N M d) ≐
      GaussianRationalFubini.row (rightCellBody cB lB dB) a (succ N) (productData P Q N M b y d) := by
  have terms : Γ ⊢[PRAAx] termsEqual (multiplyBody degreeBody) (GaussianRationalFubini.rowBody (rightCellBody cB lB dB)) (succ N)
      (pairT (inst2 cB a y) (data P (raiseRow Q M b (inst2 lB a y) (inst2 dB a y)) N M d))
      (pairT a (productData P Q N M b y d)) := by
    unfold termsEqual
    ipra_enter [hi] using [subst_data, subst_pairT, subst_raiseRow, subst_productData,
      ConciseIPRA.PTm.subst_succ]
    exact right_row_term cB lB dB (Syn.shift P) (Syn.shift Q) (Syn.shift N) (Syn.shift M) (Syn.shift b)
      (Syn.shift y) (Syn.shift d) (Syn.shift a) (var 0)
  exact (GaussianRationalFiniteSum.sum_multiply degreeBody _ (succ N) _).eqSymm.eqTrans
    (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ terms)

/-- The summand of the row `a` of the product is the sum of the rows `a` of the two double sums. -/
private theorem product_body_split (P Q N M b y d a : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (hδ : Γ ⊢[PRAAx] le (inst2 dB a y) (pw b (inst2 lB a y)))
    (splits : Γ ⊢[PRAAx] digitSplits P Q N M b (inst2 lB a y) (d + inst2 dB a y)) :
    Γ ⊢[PRAAx] inst2 (productBody cB lB dB) a (productData P Q N M b y d) ≐
      qadd
        (GaussianRationalFubini.row (leftCellBody cB lB dB) a
          (fstT (pairT (succ N) (productData P Q N M b y d))) (sndT (pairT (succ N) (productData P Q N M b y d))))
        (GaussianRationalFubini.row (rightCellBody cB lB dB) a
          (fstT (pairT (succ N) (productData P Q N M b y d)))
          (sndT (pairT (succ N) (productData P Q N M b y d)))) := by
  rw [← GaussianRationalFubini.row_sum_body_at, ← GaussianRationalFubini.row_sum_body_at]
  exact (product_body_at cB lB dB P Q N M b y d a).eqTrans
    ((qmul_congr (.eqRefl _) (raise_convolution P Q N M b _ _ d hb hδ splits)).eqTrans
      ((GaussianRationalCoefficientScaling.qmul_add _ _ _).eqTrans
        (qadd_congr
          ((left_row cB lB dB P Q N M b y d a).eqTrans
            (GaussianRationalFubini.row_sum_at (leftCellBody cB lB dB) a (succ N) _).eqSymm)
          ((right_row cB lB dB P Q N M b y d a).eqTrans
            (GaussianRationalFubini.row_sum_at (rightCellBody cB lB dB) a (succ N) _).eqSymm))))

/-! ## The columns of the two double sums -/

private theorem left_column_term (P Q N M b y d i a : PTm n) (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] inst3 (leftCellBody cB lB dB) a (fstT (pairT i (productData P Q N M b y d)))
        (sndT (pairT i (productData P Q N M b y d))) ≐
      inst2 (multiplyBody (raisingBody cB lB dB)) a (pairT (rightWeight Q M d i) (raisingData P N b y i)) := by
  rw [← GaussianRationalFubini.column_body_at]
  have cellValue : Γ ⊢[PRAAx] leftCell cB lB dB P Q N M b y d a i ≐
      qmul (rightWeight Q M d i) (raisingTerm cB lB dB P N b y i a) := by
    unfold leftCell raisingTerm
    exact (qmul_congr (.eqRefl _)
      ((term_right_weight _ Q N M d i hi).eqTrans
        (qmul_congr (raise_row_coefficient P N b _ _ i) (.eqRefl _)))).eqTrans (scale_right _ _ _)
  exact (GaussianRationalFubini.column_entry (leftCellBody cB lB dB) a i _).eqTrans
    ((left_cell_at cB lB dB P Q N M b y d a i).eqTrans
      (cellValue.eqTrans
        ((multiply_body_at (raisingBody cB lB dB) _ a _).eqTrans
          (qmul_congr (.eqRefl _) (raising_body_at cB lB dB P N b y i a))).eqSymm))

/-- The column `i` of the double sum for the left factor is the summand `i` of the Cauchy sum of
the derivative of `P` and `Q`. -/
theorem left_column (P Q N M b y K d i : PTm n) (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] GaussianRationalFubini.column (leftCellBody cB lB dB) i K (productData P Q N M b y d) ≐
      degreeTerm (derivedRow cB lB dB P N b y K) Q N M d i := by
  have terms : Γ ⊢[PRAAx] termsEqual (GaussianRationalFubini.columnBody (leftCellBody cB lB dB))
      (multiplyBody (raisingBody cB lB dB)) K (pairT i (productData P Q N M b y d))
      (pairT (rightWeight Q M d i) (raisingData P N b y i)) := by
    unfold termsEqual
    ipra_enter [ha] with [hi] using [subst_pairT, subst_productData, subst_raisingData, subst_le,
      subst_rightWeight]
    exact left_column_term cB lB dB (Syn.shift P) (Syn.shift Q) (Syn.shift N) (Syn.shift M) (Syn.shift b)
      (Syn.shift y) (Syn.shift d) (Syn.shift i) (var 0) hi
  exact (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ terms).eqTrans
    ((GaussianRationalFiniteSum.sum_multiply (raisingBody cB lB dB) _ K _).eqTrans
      ((qmul_congr (.eqRefl _) (derived_row_coefficient cB lB dB P N b y K i).eqSymm).eqTrans
        ((qmul_commutative _ _).eqTrans (term_right_weight _ Q N M d i hi).eqSymm)))

private theorem right_column_term (P Q N M b y d i a : PTm n) :
    Γ ⊢[PRAAx] inst3 (rightCellBody cB lB dB) a (fstT (pairT i (productData P Q N M b y d)))
        (sndT (pairT i (productData P Q N M b y d))) ≐
      inst2 (multiplyBody (raisingBody cB lB dB)) a
        (pairT (leftWeight P N d i) (raisingData Q M b y (monus d i))) := by
  rw [← GaussianRationalFubini.column_body_at]
  have cellValue : Γ ⊢[PRAAx] rightCell cB lB dB P Q N M b y d a i ≐
      qmul (leftWeight P N d i) (raisingTerm cB lB dB Q M b y (monus d i) a) := by
    unfold rightCell raisingTerm
    exact (qmul_congr (.eqRefl _)
      ((term_left_weight P _ N M d i).eqTrans
        (qmul_congr (.eqRefl _) (raise_row_coefficient Q M b _ _ (monus d i))))).eqTrans (scale_left _ _ _)
  exact (GaussianRationalFubini.column_entry (rightCellBody cB lB dB) a i _).eqTrans
    ((right_cell_at cB lB dB P Q N M b y d a i).eqTrans
      (cellValue.eqTrans
        ((multiply_body_at (raisingBody cB lB dB) _ a _).eqTrans
          (qmul_congr (.eqRefl _) (raising_body_at cB lB dB Q M b y (monus d i) a))).eqSymm))

/-- The column `i` of the double sum for the right factor is the summand `i` of the Cauchy sum of
`P` and the derivative of `Q`. -/
theorem right_column (P Q N M b y K d i : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalFubini.column (rightCellBody cB lB dB) i K (productData P Q N M b y d) ≐
      degreeTerm P (derivedRow cB lB dB Q M b y K) N M d i := by
  have terms : Γ ⊢[PRAAx] termsEqual (GaussianRationalFubini.columnBody (rightCellBody cB lB dB))
      (multiplyBody (raisingBody cB lB dB)) K (pairT i (productData P Q N M b y d))
      (pairT (leftWeight P N d i) (raisingData Q M b y (monus d i))) := by
    unfold termsEqual
    ipra_enter [ha] using [subst_pairT, subst_productData, subst_raisingData, subst_leftWeight,
      PTm.subst_monus]
    exact right_column_term cB lB dB (Syn.shift P) (Syn.shift Q) (Syn.shift N) (Syn.shift M) (Syn.shift b)
      (Syn.shift y) (Syn.shift d) (Syn.shift i) (var 0)
  exact (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ terms).eqTrans
    ((GaussianRationalFiniteSum.sum_multiply (raisingBody cB lB dB) _ K _).eqTrans
      ((qmul_congr (.eqRefl _) (derived_row_coefficient cB lB dB Q M b y K (monus d i)).eqSymm).eqTrans
        (term_left_weight P _ N M d i).eqSymm))

/-! ## The Leibniz rule -/

private theorem left_total_term (P Q N M b y K d i : PTm n) (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] GaussianRationalFubini.column (leftCellBody cB lB dB) i (fstT (pairT K (productData P Q N M b y d)))
        (sndT (pairT K (productData P Q N M b y d))) ≐
      inst2 degreeBody i (data (derivedRow cB lB dB P N b y K) Q N M d) := by
  rw [← GaussianRationalFubini.column_sum_body_at]
  exact (GaussianRationalFubini.column_sum_at (leftCellBody cB lB dB) i K _).eqTrans
    ((left_column cB lB dB P Q N M b y K d i hi).eqTrans (degree_body_at _ Q N M d i).eqSymm)

private theorem right_total_term (P Q N M b y K d i : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalFubini.column (rightCellBody cB lB dB) i (fstT (pairT K (productData P Q N M b y d)))
        (sndT (pairT K (productData P Q N M b y d))) ≐
      inst2 degreeBody i (data P (derivedRow cB lB dB Q M b y K) N M d) := by
  rw [← GaussianRationalFubini.column_sum_body_at]
  exact (GaussianRationalFubini.column_sum_at (rightCellBody cB lB dB) i K _).eqTrans
    ((right_column cB lB dB P Q N M b y K d i).eqTrans (degree_body_at P _ N M d i).eqSymm)

/-- The double sum for the left factor is the Cauchy sum of the derivative of `P` and `Q`. -/
theorem left_total (P Q N M b y K d : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalFubini.rowFirst (leftCellBody cB lB dB) K (succ N) (productData P Q N M b y d) ≐
      degreeConvolution (derivedRow cB lB dB P N b y K) Q N M d := by
  have terms : Γ ⊢[PRAAx] termsEqual (GaussianRationalFubini.columnSumBody (leftCellBody cB lB dB)) degreeBody (succ N)
      (pairT K (productData P Q N M b y d)) (data (derivedRow cB lB dB P N b y K) Q N M d) := by
    unfold termsEqual
    ipra_enter [hi] using [subst_pairT, subst_productData, subst_data, subst_derivedRow,
      ConciseIPRA.PTm.subst_succ]
    exact left_total_term cB lB dB (Syn.shift P) (Syn.shift Q) (Syn.shift N) (Syn.shift M) (Syn.shift b)
      (Syn.shift y) (Syn.shift K) (Syn.shift d) (var 0) (Order.le_of_lt_succ hi)
  exact (GaussianRationalFubini.fubini (leftCellBody cB lB dB) K (succ N) _).eqTrans
    (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ terms)

/-- The double sum for the right factor is the Cauchy sum of `P` and the derivative of `Q`. -/
theorem right_total (P Q N M b y K d : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalFubini.rowFirst (rightCellBody cB lB dB) K (succ N) (productData P Q N M b y d) ≐
      degreeConvolution P (derivedRow cB lB dB Q M b y K) N M d := by
  have terms : Γ ⊢[PRAAx] termsEqual (GaussianRationalFubini.columnSumBody (rightCellBody cB lB dB)) degreeBody (succ N)
      (pairT K (productData P Q N M b y d)) (data P (derivedRow cB lB dB Q M b y K) N M d) := by
    unfold termsEqual
    ipra_enter [hi] using [subst_pairT, subst_productData, subst_data, subst_derivedRow,
      ConciseIPRA.PTm.subst_succ]
    exact right_total_term cB lB dB (Syn.shift P) (Syn.shift Q) (Syn.shift N) (Syn.shift M) (Syn.shift b)
      (Syn.shift y) (Syn.shift K) (Syn.shift d) (var 0)
  exact (GaussianRationalFubini.fubini (rightCellBody cB lB dB) K (succ N) _).eqTrans
    (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ terms)

/-- The Leibniz rule for a finite sum of derivations `c_a · x_{l'_a} ∂/∂x_{l_a}`, `a < K`, at a
positive radix: if every shift `δ_a` is at most `b ^ l_a` and the digit hypothesis of the product
rule holds for every `a < K` at the degree `d + δ_a`, the coefficient of degree `d` of the derivation
applied to the product of `P` and `Q` is the Cauchy sum of the derivative of `P` and `Q` plus the
Cauchy sum of `P` and the derivative of `Q`, at `d`. -/
theorem derivation_convolution (P Q N M b y K d : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (shifts : Γ ⊢[PRAAx] shiftsBelow lB dB b y K)
    (splits : Γ ⊢[PRAAx] familySplits lB dB P Q N M b y K d) :
    Γ ⊢[PRAAx] productSum cB lB dB P Q N M b y K d ≐
      qadd (degreeConvolution (derivedRow cB lB dB P N b y K) Q N M d)
        (degreeConvolution P (derivedRow cB lB dB Q M b y K) N M d) := by
  have terms : Γ ⊢[PRAAx] termsEqual (productBody cB lB dB)
      (GaussianRationalFiniteSum.addBody (GaussianRationalFubini.rowSumBody (leftCellBody cB lB dB))
        (GaussianRationalFubini.rowSumBody (rightCellBody cB lB dB))) K
      (productData P Q N M b y d) (pairT (succ N) (productData P Q N M b y d)) := by
    unfold termsEqual
    ipra_enter [ha] with [hb, shifts, splits] using [subst_shiftsBelow, subst_familySplits, subst_productData,
      subst_pairT, ConciseIPRA.PTm.subst_succ, PTm.subst_pred]
    exact product_body_split cB lB dB _ _ _ _ _ _ _ (var 0) hb
      (shifts_below_at lB dB _ _ _ (var 0) shifts ha)
      (family_splits_at lB dB _ _ _ _ _ _ _ _ (var 0) splits ha)
  exact (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ terms).eqTrans
    ((GaussianRationalFiniteSum.sum_add _ _ _ _).eqTrans
      (qadd_congr (left_total cB lB dB P Q N M b y K d) (right_total cB lB dB P Q N M b y K d)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSemiDerivation
