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
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero qadd qmul)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_left qmul_zero_right)
open LeanProofs.IPRA.Analysis.GaussianRationalLowCoefficientConvolution
  (exponentCoefficient exponent_inside exponent_outside data)
open LeanProofs.IPRA.Analysis.GaussianRationalDegreeConvolution (degreeTerm degreeConvolution)
open LeanProofs.IPRA.Analysis.GaussianReciprocalHorner (qmul_associative)
open LeanProofs.IPRA.Analysis.GaussianRationalPowerAlgebra (qmul_commutative)
open LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum (termsEqual multiplyBody multiply_body_at)
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums (zeroTerms sum_zero_of_terms)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)
open SourceCoefficientReductionSemiEuler (digitScalar eulerCoefficient digitSplits)
open SourceCoefficientReductionSemiRaising (raiseRow raise_row_coefficient raise_convolution)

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

ipra_subst rightWeight
ipra_subst leftWeight

theorem term_right_weight (X Q N M d i : PTm n) (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] degreeTerm X Q N M d i ≐ qmul (exponentCoefficient X N i) (rightWeight Q M d i) :=
  .orE (lt_or_le d i)
    ((term_after X Q N M d i Prf.hyp0).eqTrans
      ((qmul_congr (.eqRefl _)
        (RationalArithmetic.select_zero _ _ _ (AnalyticNumberTheory.Totatives.sg_le Prf.hyp0))).eqTrans
        (qmul_zero_right _)).eqSymm)
    ((term_inside X Q N M d i Prf.hyp0).eqTrans
      (qmul_congr (exponent_inside X N i hi.wk).eqSymm
        (RationalArithmetic.select_one _ _ _
          (AnalyticNumberTheory.Totatives.sg_lt ((succ_monus_succ _ _).eqTrans Prf.hyp0))).eqSymm))

theorem term_left_weight (P Y N M d i : PTm n) :
    Γ ⊢[PRAAx] degreeTerm P Y N M d i ≐ qmul (leftWeight P N d i) (exponentCoefficient Y M (monus d i)) :=
  .orE (lt_or_le d i)
    ((term_after P Y N M d i Prf.hyp0).eqTrans
      ((qmul_congr (RationalArithmetic.select_zero _ _ _ (AnalyticNumberTheory.Totatives.sg_le Prf.hyp0))
        (.eqRefl _)).eqTrans (qmul_zero_left _)).eqSymm)
    ((term_inside P Y N M d i Prf.hyp0).eqTrans
      (qmul_congr (RationalArithmetic.select_one _ _ _
        (AnalyticNumberTheory.Totatives.sg_lt ((succ_monus_succ _ _).eqTrans Prf.hyp0))).eqSymm (.eqRefl _)))

/-! ## The derivation on a buffer -/

/-- The summand of the row `a`: `c_a` times the coefficient of `x_{l_a} ∂/∂x_{l_a} C` at
`d + δ_a`. -/
def raisingTerm (C N b y d a : PTm n) : PTm n :=
  qmul (inst2 cB a y) (eulerCoefficient C N b (inst2 lB a y) (d + inst2 dB a y))

ipra_subst raisingTerm

/-- The data of `raisingSum`. -/
def raisingData (C N b y d : PTm n) : PTm n := pairT C (pairT N (pairT b (pairT y d)))

ipra_subst raisingData

/-- The summand program of `raisingSum`. -/
def raisingBody : PTm 2 :=
  raisingTerm cB lB dB (fstT (var 1)) (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1))))
    (fstT (sndT (sndT (sndT (var 1))))) (sndT (sndT (sndT (sndT (var 1))))) (var 0)

theorem raising_body_at (C N b y d a : PTm n) :
    Γ ⊢[PRAAx] inst2 (raisingBody cB lB dB) a (raisingData C N b y d) ≐ raisingTerm cB lB dB C N b y d a := by
  simp [raisingBody, raisingData, inst2]
  have t1 := snd_pair (Γ := Γ) C (pairT N (pairT b (pairT y d)))
  have t2 := t1.sndE
  have t3 := t2.sndE
  ipra_congr (raisingTerm cB lB dB (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [fst_pair C (pairT N (pairT b (pairT y d))), t1.fstE, t2.fstE, t3.fstE, t3.sndE, .eqRefl a]

/-- The coefficient of degree `d` of the derivation applied to the buffer `C` of horizon `N`. -/
def raisingSum (C N b y K d : PTm n) : PTm n :=
  GaussianRationalFiniteSum.sum (raisingBody cB lB dB) K (raisingData C N b y d)

ipra_subst raisingSum

theorem raising_sum_congr (C N b y K : PTm n) {d d' : PTm n} (h : Γ ⊢[PRAAx] d ≐ d') :
    Γ ⊢[PRAAx] raisingSum cB lB dB C N b y K d ≐ raisingSum cB lB dB C N b y K d' := by
  ipra_congr (raisingSum cB lB dB (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [.eqRefl C, .eqRefl N, .eqRefl b, .eqRefl y, .eqRefl K, h]

/-- Above the horizon every summand is zero. -/
theorem raising_term_outside (C N b y d a : PTm n) (h : Γ ⊢[PRAAx] lt N d) :
    Γ ⊢[PRAAx] raisingTerm cB lB dB C N b y d a ≐ qzero :=
  (qmul_congr (.eqRefl _)
    ((qmul_congr (.eqRefl _)
      (exponent_outside C N _ (lt_of_lt_of_le h (le_add_right d (inst2 dB a y))))).eqTrans
      (qmul_zero_right _))).eqTrans (qmul_zero_right _)

/-- Above the horizon the derivation has no coefficient. -/
theorem raising_sum_outside (C N b y K d : PTm n) (h : Γ ⊢[PRAAx] lt N d) :
    Γ ⊢[PRAAx] raisingSum cB lB dB C N b y K d ≐ qzero := by
  refine sum_zero_of_terms _ _ _ ?_
  unfold zeroTerms
  ipra_enter [ha] with [h]
  exact (raising_body_at cB lB dB _ _ _ _ _ (var 0)).eqTrans
    (raising_term_outside cB lB dB _ _ _ _ _ (var 0) h)

/-! ## The buffer of the derivation -/

/-- The data of `derivedRow`. -/
def derivedData (C N b y K : PTm n) : PTm n := pairT C (pairT N (pairT b (pairT y K)))

ipra_subst derivedData

/-- The entry program of `derivedRow`: the entry `j` is the coefficient of degree `N - j`. -/
def derivedBody : PTm 2 :=
  raisingSum cB lB dB (fstT (var 1)) (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1))))
    (fstT (sndT (sndT (sndT (var 1))))) (sndT (sndT (sndT (sndT (var 1)))))
    (monus (fstT (sndT (var 1))) (var 0))

/-- The buffer of horizon `N` of the derivation applied to the buffer `C` of horizon `N`. -/
def derivedRow (C N b y K : PTm n) : PTm n :=
  sequence (derivedBody cB lB dB) (succ N) (derivedData C N b y K)

ipra_subst derivedRow

theorem derived_body_at (C N b y K j : PTm n) :
    Γ ⊢[PRAAx] inst2 (derivedBody cB lB dB) j (derivedData C N b y K) ≐
      raisingSum cB lB dB C N b y K (monus N j) := by
  simp [derivedBody, derivedData, inst2]
  have t1 := snd_pair (Γ := Γ) C (pairT N (pairT b (pairT y K)))
  have t2 := t1.sndE
  have t3 := t2.sndE
  ipra_congr (raisingSum cB lB dB (var 0) (var 1) (var 2) (var 3) (var 4) (monus (var 1) (var 5)) : PTm 6)
    with [fst_pair C (pairT N (pairT b (pairT y K))), t1.fstE, t2.fstE, t3.fstE, t3.sndE, .eqRefl j]

/-- The coefficient of degree `e` of `derivedRow` is the derivation sum at `e`, at every degree. -/
theorem derived_row_coefficient (C N b y K e : PTm n) :
    Γ ⊢[PRAAx] exponentCoefficient (derivedRow cB lB dB C N b y K) N e ≐ raisingSum cB lB dB C N b y K e :=
  .orE (lt_or_le N e)
    ((exponent_outside _ _ _ Prf.hyp0).eqTrans (raising_sum_outside cB lB dB C N b y K e Prf.hyp0).eqSymm)
    ((exponent_inside _ _ _ Prf.hyp0).eqTrans
      ((sequence_decode (derivedBody cB lB dB) (Order.lt_succ_of_le (Common.monus_le_self (Γ := le e N :: Γ) N e))
          (x := derivedData C N b y K)).eqTrans
        ((derived_body_at cB lB dB C N b y K _).eqTrans
          (raising_sum_congr cB lB dB C N b y K (Common.monus_monus_of_le Prf.hyp0)))))

/-! ## The hypotheses on the family -/

/-- For every `a < K` the shift `δ_a` is at most `b ^ l_a`. -/
def shiftsBelow (b y K : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift K) ⟶
    le (inst2 dB (var 0) (Syn.shift y)) (pw (Syn.shift b) (inst2 lB (var 0) (Syn.shift y))))

ipra_subst shiftsBelow [subst_up_shift']

theorem shifts_below_at (b y K a : PTm n) (h : Γ ⊢[PRAAx] shiftsBelow lB dB b y K) (ha : Γ ⊢[PRAAx] lt a K) :
    Γ ⊢[PRAAx] le (inst2 dB a y) (pw b (inst2 lB a y)) := by
  ipra_elim h at a with [ha] using [shiftsBelow]

/-- For every `a < K` the digit hypothesis of the product rule holds for the label `l_a` at the
degree `d + δ_a`. -/
def familySplits (P Q N M b y K d : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift K) ⟶
    digitSplits (Syn.shift P) (Syn.shift Q) (Syn.shift N) (Syn.shift M) (Syn.shift b)
      (inst2 lB (var 0) (Syn.shift y)) (Syn.shift d + inst2 dB (var 0) (Syn.shift y)))

ipra_subst familySplits [subst_up_shift']

theorem family_splits_at (P Q N M b y K d a : PTm n) (h : Γ ⊢[PRAAx] familySplits lB dB P Q N M b y K d)
    (ha : Γ ⊢[PRAAx] lt a K) :
    Γ ⊢[PRAAx] digitSplits P Q N M b (inst2 lB a y) (d + inst2 dB a y) := by
  ipra_elim h at a with [ha] using [familySplits]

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

ipra_subst productTerm
ipra_subst leftCell
ipra_subst rightCell

/-- The data of the sums over the product. -/
def productData (P Q N M b y d : PTm n) : PTm n :=
  pairT P (pairT Q (pairT N (pairT M (pairT b (pairT y d)))))

ipra_subst productData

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
  simp [productBody, productData, inst2]
  have t1 := snd_pair (Γ := Γ) P (pairT Q (pairT N (pairT M (pairT b (pairT y d)))))
  have t2 := t1.sndE
  have t3 := t2.sndE
  have t4 := t3.sndE
  have t5 := t4.sndE
  ipra_congr (productTerm cB lB dB (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
    with [fst_pair P (pairT Q (pairT N (pairT M (pairT b (pairT y d))))), t1.fstE, t2.fstE, t3.fstE, t4.fstE,
      t5.fstE, t5.sndE, .eqRefl a]

theorem left_cell_at (P Q N M b y d a i : PTm n) :
    Γ ⊢[PRAAx] inst3 (leftCellBody cB lB dB) a i (productData P Q N M b y d) ≐
      leftCell cB lB dB P Q N M b y d a i := by
  simp [leftCellBody, productData, inst3]
  have t1 := snd_pair (Γ := Γ) P (pairT Q (pairT N (pairT M (pairT b (pairT y d)))))
  have t2 := t1.sndE
  have t3 := t2.sndE
  have t4 := t3.sndE
  have t5 := t4.sndE
  ipra_congr (leftCell cB lB dB (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) : PTm 9)
    with [fst_pair P (pairT Q (pairT N (pairT M (pairT b (pairT y d))))), t1.fstE, t2.fstE, t3.fstE, t4.fstE,
      t5.fstE, t5.sndE, .eqRefl a, .eqRefl i]

theorem right_cell_at (P Q N M b y d a i : PTm n) :
    Γ ⊢[PRAAx] inst3 (rightCellBody cB lB dB) a i (productData P Q N M b y d) ≐
      rightCell cB lB dB P Q N M b y d a i := by
  simp [rightCellBody, productData, inst3]
  have t1 := snd_pair (Γ := Γ) P (pairT Q (pairT N (pairT M (pairT b (pairT y d)))))
  have t2 := t1.sndE
  have t3 := t2.sndE
  have t4 := t3.sndE
  have t5 := t4.sndE
  ipra_congr (rightCell cB lB dB (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) : PTm 9)
    with [fst_pair P (pairT Q (pairT N (pairT M (pairT b (pairT y d))))), t1.fstE, t2.fstE, t3.fstE, t4.fstE,
      t5.fstE, t5.sndE, .eqRefl a, .eqRefl i]

/-- The coefficient of degree `d` of the derivation applied to the product of `P` and `Q`. -/
def productSum (P Q N M b y K d : PTm n) : PTm n :=
  GaussianRationalFiniteSum.sum (productBody cB lB dB) K (productData P Q N M b y d)

ipra_subst productSum

/-! ## The rows of the two double sums -/

/-- `c_a` times the Cauchy sum of the derivative of `P` in the row `a` and `Q` is the row `a` of
the double sum for the left factor. -/
theorem left_row (P Q N M b y d a : PTm n) :
    Γ ⊢[PRAAx] qmul (inst2 cB a y)
        (degreeConvolution (raiseRow P N b (inst2 lB a y) (inst2 dB a y)) Q N M d) ≐
      GaussianRationalFubini.row (leftCellBody cB lB dB) a (succ N) (productData P Q N M b y d) := by
  refine (GaussianRationalFiniteSum.sum_multiply degreeBody _ (succ N) _).eqSymm.eqTrans
    (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_)
  unfold termsEqual; ipra_enter [hi]
  rw [← GaussianRationalFubini.row_body_at]
  exact (multiply_body_at degreeBody _ (var 0) _).eqTrans
    ((qmul_congr (.eqRefl _) (degree_body_at _ _ _ _ _ (var 0))).eqTrans
      ((GaussianRationalFubini.row_entry (leftCellBody cB lB dB) _ (var 0) _).eqTrans
        (left_cell_at cB lB dB _ _ _ _ _ _ _ _ (var 0))).eqSymm)

/-- The same for the right factor. -/
theorem right_row (P Q N M b y d a : PTm n) :
    Γ ⊢[PRAAx] qmul (inst2 cB a y)
        (degreeConvolution P (raiseRow Q M b (inst2 lB a y) (inst2 dB a y)) N M d) ≐
      GaussianRationalFubini.row (rightCellBody cB lB dB) a (succ N) (productData P Q N M b y d) := by
  refine (GaussianRationalFiniteSum.sum_multiply degreeBody _ (succ N) _).eqSymm.eqTrans
    (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_)
  unfold termsEqual; ipra_enter [hi]
  rw [← GaussianRationalFubini.row_body_at]
  exact (multiply_body_at degreeBody _ (var 0) _).eqTrans
    ((qmul_congr (.eqRefl _) (degree_body_at _ _ _ _ _ (var 0))).eqTrans
      ((GaussianRationalFubini.row_entry (rightCellBody cB lB dB) _ (var 0) _).eqTrans
        (right_cell_at cB lB dB _ _ _ _ _ _ _ _ (var 0))).eqSymm)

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

/-- The column `i` of the double sum for the left factor is the summand `i` of the Cauchy sum of
the derivative of `P` and `Q`. -/
theorem left_column (P Q N M b y K d i : PTm n) (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] GaussianRationalFubini.column (leftCellBody cB lB dB) i K (productData P Q N M b y d) ≐
      degreeTerm (derivedRow cB lB dB P N b y K) Q N M d i := by
  refine (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_).eqTrans
    ((GaussianRationalFiniteSum.sum_multiply (raisingBody cB lB dB) (rightWeight Q M d i) K
      (raisingData P N b y i)).eqTrans
      ((qmul_congr (.eqRefl _) (derived_row_coefficient cB lB dB P N b y K i).eqSymm).eqTrans
        ((qmul_commutative _ _).eqTrans (term_right_weight _ Q N M d i hi).eqSymm)))
  unfold termsEqual; ipra_enter [ha] with [hi]
  rw [← GaussianRationalFubini.column_body_at]
  exact (GaussianRationalFubini.column_entry (leftCellBody cB lB dB) (var 0) _ _).eqTrans
    ((left_cell_at cB lB dB _ _ _ _ _ _ _ (var 0) _).eqTrans
      (((qmul_congr (.eqRefl _) ((term_right_weight _ _ _ _ _ _ hi).eqTrans
        (qmul_congr (raise_row_coefficient _ _ _ _ _ _) (.eqRefl _)))).eqTrans (scale_right _ _ _)).eqTrans
        ((multiply_body_at (raisingBody cB lB dB) _ (var 0) _).eqTrans
          (qmul_congr (.eqRefl _) (raising_body_at cB lB dB _ _ _ _ _ (var 0)))).eqSymm))

/-- The column `i` of the double sum for the right factor is the summand `i` of the Cauchy sum of
`P` and the derivative of `Q`. -/
theorem right_column (P Q N M b y K d i : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalFubini.column (rightCellBody cB lB dB) i K (productData P Q N M b y d) ≐
      degreeTerm P (derivedRow cB lB dB Q M b y K) N M d i := by
  refine (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_).eqTrans
    ((GaussianRationalFiniteSum.sum_multiply (raisingBody cB lB dB) (leftWeight P N d i) K
      (raisingData Q M b y (monus d i))).eqTrans
      ((qmul_congr (.eqRefl _) (derived_row_coefficient cB lB dB Q M b y K (monus d i)).eqSymm).eqTrans
        (term_left_weight P _ N M d i).eqSymm))
  unfold termsEqual; ipra_enter [ha]
  rw [← GaussianRationalFubini.column_body_at]
  exact (GaussianRationalFubini.column_entry (rightCellBody cB lB dB) (var 0) _ _).eqTrans
    ((right_cell_at cB lB dB _ _ _ _ _ _ _ (var 0) _).eqTrans
      (((qmul_congr (.eqRefl _) ((term_left_weight _ _ _ _ _ _).eqTrans
        (qmul_congr (.eqRefl _) (raise_row_coefficient _ _ _ _ _ _)))).eqTrans (scale_left _ _ _)).eqTrans
        ((multiply_body_at (raisingBody cB lB dB) _ (var 0) _).eqTrans
          (qmul_congr (.eqRefl _) (raising_body_at cB lB dB _ _ _ _ _ (var 0)))).eqSymm))

/-! ## The Leibniz rule -/

/-- The double sum for the left factor is the Cauchy sum of the derivative of `P` and `Q`. -/
theorem left_total (P Q N M b y K d : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalFubini.rowFirst (leftCellBody cB lB dB) K (succ N) (productData P Q N M b y d) ≐
      degreeConvolution (derivedRow cB lB dB P N b y K) Q N M d := by
  refine (GaussianRationalFubini.fubini (leftCellBody cB lB dB) K (succ N) _).eqTrans
    (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_)
  unfold termsEqual; ipra_enter [hi]
  rw [← GaussianRationalFubini.column_sum_body_at]
  exact (GaussianRationalFubini.column_sum_at (leftCellBody cB lB dB) (var 0) _ _).eqTrans
    ((left_column cB lB dB _ _ _ _ _ _ _ _ (var 0) (Order.le_of_lt_succ hi)).eqTrans
      (degree_body_at _ _ _ _ _ (var 0)).eqSymm)

/-- The double sum for the right factor is the Cauchy sum of `P` and the derivative of `Q`. -/
theorem right_total (P Q N M b y K d : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalFubini.rowFirst (rightCellBody cB lB dB) K (succ N) (productData P Q N M b y d) ≐
      degreeConvolution P (derivedRow cB lB dB Q M b y K) N M d := by
  refine (GaussianRationalFubini.fubini (rightCellBody cB lB dB) K (succ N) _).eqTrans
    (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_)
  unfold termsEqual; ipra_enter [hi]
  rw [← GaussianRationalFubini.column_sum_body_at]
  exact (GaussianRationalFubini.column_sum_at (rightCellBody cB lB dB) (var 0) _ _).eqTrans
    ((right_column cB lB dB _ _ _ _ _ _ _ _ (var 0)).eqTrans
      (degree_body_at _ _ _ _ _ (var 0)).eqSymm)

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
  refine (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_).eqTrans
    ((GaussianRationalFiniteSum.sum_add (GaussianRationalFubini.rowSumBody (leftCellBody cB lB dB))
        (GaussianRationalFubini.rowSumBody (rightCellBody cB lB dB)) K
        (pairT (succ N) (productData P Q N M b y d))).eqTrans
      (qadd_congr (left_total cB lB dB P Q N M b y K d) (right_total cB lB dB P Q N M b y K d)))
  unfold termsEqual; ipra_enter [ha] with [hb, shifts, splits]
  exact product_body_split cB lB dB _ _ _ _ _ _ _ (var 0) hb
    (shifts_below_at lB dB _ _ _ (var 0) shifts ha)
    (family_splits_at lB dB _ _ _ _ _ _ _ _ (var 0) splits ha)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSemiDerivation
