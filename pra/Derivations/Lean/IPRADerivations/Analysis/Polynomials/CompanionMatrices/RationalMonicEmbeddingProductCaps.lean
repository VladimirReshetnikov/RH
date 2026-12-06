import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicEmbeddingUniformResidual

/-! # Common radii for the two original embedding matrix products

A bound on the sampled embedding value gives the diagonal product's
entry radius. The actual monic evaluation residual adds an explicit
amount to bound the corresponding original multiplication entry.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMonicEmbeddingProductCaps

open_ipra
open GaussianCharacteristicFactorBounds (entryBounds rowBounds)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open GaussianRationalFiniteUpperProduct (factorsBounded subst_factorsBounded)
open GaussianScalarListedDiagonal (listBody)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMonicNorm (input)
open GaussianPolynomialMultiplicationResidualBound (leadingRows)
open GaussianRationalDistanceOrder
  (distance_congr distance_radius_mono_den distance_symmetric norm_from_distance_same)
open GaussianRationalFiberVandermonde (W W_lookup weight_upper)
open GaussianRationalHorner (positive_product)
open GaussianRationalMatrixFiniteSums (matrixProduct)
open GaussianRationalMetric (bounded)
open GaussianRationalPowerDifference (bounded_power_integer)
open GaussianRationalReciprocal (bound_congr bounded_product_one_right)
open GaussianRationalVariableHornerBudget (size denominator denominator_positive)
open RationalGaussianEmbedding (embed scalarZero)
open RationalMonicEmbeddingDiagonal (embeddingDiagonal sampledValues embedding_diagonal_residual)
open RationalMonicEmbeddingUniformResidual (rootRows root_row_at size_monotone)
open RationalMonicScalarNorm (embeddedMatrix)
open RationalMonicVandermondeResidual (coefficientRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "entry" => Foundations.MasterCertificate.entry
local notation "length" => Foundations.SequenceComposition.length
local notation "stageData" => GaussianPolynomialMultiplicationMatrix.data

/-- The literal products admit a common radius paid at the full matrix
size and independent of the sample's approximation denominator. -/
theorem product_caps_at (F G m L R A B U V r j : PTm n)
    (h : Γ ⊢[PRAAx] input F G m zero zero) (hs : Γ ⊢[PRAAx] length L ≐ m)
    (hR : Γ ⊢[PRAAx] le one R) (hB : Γ ⊢[PRAAx] le one B) (hV : Γ ⊢[PRAAx] le one V)
    (rows : Γ ⊢[PRAAx] rootRows F m L R A B)
    (hr : Γ ⊢[PRAAx] lt r m) (hj : Γ ⊢[PRAAx] lt j m)
    (hValue : Γ ⊢[PRAAx] bounded (entry (sampledValues G m L) r) U V) :
    let C := leadingRows (stageData (coefficientRows F m) (coefficientRows G m) m zero zero) (embed scalarZero) m
    let M := U*pw R m+A*size C R m
    Γ ⊢[PRAAx] bounded (cell (matrixProduct (W L m) (embeddedMatrix F G m) m) r j) M one ⋏
      bounded (cell (matrixProduct (embeddingDiagonal G m L) (W L m) m) r j) M one := by
  let C := leadingRows (stageData (coefficientRows F m) (coefficientRows G m) m zero zero) (embed scalarZero) m
  let X := cell (matrixProduct (W L m) (embeddedMatrix F G m) m) r j
  let Y := cell (matrixProduct (embeddingDiagonal G m L) (W L m) m) r j
  let Q := B*denominator C
  let Uc := U*pw R m
  let Vc := A*size C R m
  have den : Γ ⊢[PRAAx] le one Q := positive_product _ _ hB (denominator_positive C)
  have point := root_row_at F m L R A B r rows hr
  have inList := lt_congr (.eqRefl _) hs.eqSymm hr
  have ypow := bounded_power_integer _ R j point.andE₁
  have wy := bound_congr ((W_lookup L m r j hr hj).eqTrans (weight_upper L r j inList)).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_radius_mono_one (GaussianFactorBudget.power_monotone_length R j m hR (le_of_lt hj)) ypow)
  have product := bounded_product_one_right hV hValue wy
  have eval := GaussianScalarListedDiagonal.left_action (sampledValues G m L) m (W L m) r j hr hj
  have right : Γ ⊢[PRAAx] bounded Y Uc one :=
    GaussianCoefficientNameBounds.bounded_radius_mono_den (le_refl one) hV
      (bound_congr eval.eqSymm (.eqRefl _) (.eqRefl _) product)
  have near := embedding_diagonal_residual F G m L r j R A B h hs hr hj point.andE₁ hB point.andE₂
  have unit := distance_radius_mono_den (le_refl one) den (distance_symmetric _ _ _ _ den near)
  have growth := size_monotone C R j m hR (le_of_lt hj)
  have widen := GaussianRationalDistanceOrder.distance_radius_mono X Y (A*size C R j) one Vc one
    (le_refl one) (le_refl one) (mul_le_mul_right one (mul_le_mul_left A growth)) unit
  exact .andI (bound_congr (.eqRefl _) (add_comm Vc Uc) (.eqRefl _)
    (norm_from_distance_same (le_refl one) widen right))
    (bounded_radius_mono_one (le_add_right Uc Vc) right)

private theorem value_bound_at (L m U V i : PTm n)
    (h : Γ ⊢[PRAAx] factorsBounded listBody m L U V) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] bounded (entry L i) U V := by
  have rule : Γ ⊢[PRAAx] lt i m ⟶ bounded (entry L i) U V := by
    simpa only [factorsBounded, listBody, inst2, Fm.subst_imp, subst_lt, subst_inst2, GaussianRationalMetric.subst_bounded,
      Foundations.MasterCertificate.subst_entry, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift,
      Matrix.cons_val_zero, Matrix.cons_val_one] using h.allE i
  exact rule.impE hi

private def productTable (F G m L : PTm n) (left : Bool) : PTm n :=
  if left then matrixProduct (W L m) (embeddedMatrix F G m) m
  else matrixProduct (embeddingDiagonal G m L) (W L m) m

set_option maxHeartbeats 800000 in
private theorem all_product_caps_side (F G m L R A B U V : PTm n) (left : Bool)
    (h : Γ ⊢[PRAAx] input F G m zero zero) (hs : Γ ⊢[PRAAx] length L ≐ m)
    (hR : Γ ⊢[PRAAx] le one R) (hB : Γ ⊢[PRAAx] le one B) (hV : Γ ⊢[PRAAx] le one V)
    (rows : Γ ⊢[PRAAx] rootRows F m L R A B)
    (hValues : Γ ⊢[PRAAx] factorsBounded listBody m (sampledValues G m L) U V) :
    let C := leadingRows (stageData (coefficientRows F m) (coefficientRows G m) m zero zero) (embed scalarZero) m
    Γ ⊢[PRAAx] entryBounds (productTable F G m L left) m (U*pw R m+A*size C R m) := by
  let C := leadingRows (stageData (coefficientRows F m) (coefficientRows G m) m zero zero) (embed scalarZero) m
  refine .allI (.impI (.allI (.impI ?_)))
  let sh (u : PTm n) := Syn.shift (Syn.shift u)
  let i : PTm (n+2) := var 1
  let j : PTm (n+2) := var 0
  let Δ := lt j (sh m) :: lt i (sh m) :: (Γ.map Fm.shift).map Fm.shift
  have hs' : Δ ⊢[PRAAx] length (sh L) ≐ sh m := by
    simpa only [Δ, sh, Fm.shift, Fm.subst_eq, Syn.shift, Foundations.SequenceComposition.subst_length] using hs.shift.shift.wk.wk
  have h' : Δ ⊢[PRAAx] input (sh F) (sh G) (sh m) zero zero := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, GaussianPolynomialMonicNorm.subst_input, PTm.subst_zero] using h.shift.shift.wk.wk
  have rs : Δ ⊢[PRAAx] rootRows (sh F) (sh m) (sh L) (sh R) (sh A) (sh B) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, RationalMonicEmbeddingUniformResidual.subst_rootRows] using rows.shift.shift.wk.wk
  have vals : Δ ⊢[PRAAx] factorsBounded listBody (sh m) (sampledValues (sh G) (sh m) (sh L)) (sh U) (sh V) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, subst_factorsBounded, RationalMonicEmbeddingDiagonal.subst_sampledValues]
      using hValues.shift.shift.wk.wk
  have source := product_caps_at (sh F) (sh G) (sh m) (sh L) (sh R) (sh A) (sh B) (sh U) (sh V) i j h' hs'
    (Order.shift_one_le (Order.shift_one_le hR)).wk.wk (Order.shift_one_le (Order.shift_one_le hB)).wk.wk
    (Order.shift_one_le (Order.shift_one_le hV)).wk.wk rs Prf.hyp1 Prf.hyp0
    (value_bound_at _ _ _ _ _ vals Prf.hyp1)
  let Cs := leadingRows (stageData (coefficientRows (sh F) (sh m)) (coefficientRows (sh G) (sh m))
    (sh m) zero zero) (embed scalarZero) (sh m)
  have cap : Δ ⊢[PRAAx] bounded (cell (productTable (sh F) (sh G) (sh m) (sh L) left) i j)
      (sh U*pw (sh R) (sh m)+sh A*size Cs (sh R) (sh m)) one := by
    cases left
    · exact source.andE₂
    · exact source.andE₁
  cases left <;> simpa only [C, Cs, Δ, sh, i, j, productTable, if_true, if_false, Bool.false_eq_true,
    List.map_cons, Fm.shift, subst_lt, Syn.shift, Syn.subst_var, Fin.succ_zero_eq_one,
    GaussianRationalFiberVandermonde.subst_W, GaussianRationalMatrixFiniteSums.subst_matrixProduct,
    RationalMonicScalarNorm.subst_embeddedMatrix, RationalMonicEmbeddingDiagonal.subst_embeddingDiagonal,
    GaussianRationalVariableHornerBudget.subst_size, GaussianPolynomialMultiplicationResidualBound.subst_leadingRows,
    GaussianPolynomialMultiplicationMatrix.subst_data, RationalMonicVandermondeResidual.subst_coefficientRows,
    RationalGaussianEmbedding.subst_embed, RationalGaussianEmbedding.subst_scalarZero,
    subst_ap2, PTm.subst_succ, PTm.subst_zero, PTm.subst_mul, PTm.subst_add] using cap

/-- One uniform radius bounds both actual products throughout the
original matrix at refined root sampling clocks. -/
theorem all_product_caps (F G m L R A B U V : PTm n)
    (h : Γ ⊢[PRAAx] input F G m zero zero) (hs : Γ ⊢[PRAAx] length L ≐ m)
    (hR : Γ ⊢[PRAAx] le one R) (hB : Γ ⊢[PRAAx] le one B) (hV : Γ ⊢[PRAAx] le one V)
    (rows : Γ ⊢[PRAAx] rootRows F m L R A B)
    (hValues : Γ ⊢[PRAAx] factorsBounded listBody m (sampledValues G m L) U V) :
    let C := leadingRows (stageData (coefficientRows F m) (coefficientRows G m) m zero zero) (embed scalarZero) m
    let M := U*pw R m+A*size C R m
    Γ ⊢[PRAAx] entryBounds (matrixProduct (W L m) (embeddedMatrix F G m) m) m M ⋏
      entryBounds (matrixProduct (embeddingDiagonal G m L) (W L m) m) m M :=
  .andI (all_product_caps_side F G m L R A B U V true h hs hR hB hV rows hValues)
    (all_product_caps_side F G m L R A B U V false h hs hR hB hV rows hValues)

end LeanProofs.IPRA.Analysis.RationalMonicEmbeddingProductCaps
