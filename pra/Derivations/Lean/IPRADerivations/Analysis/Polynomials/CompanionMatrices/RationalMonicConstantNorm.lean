import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicScalarNorm
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianMonicOrbitCoordinates
import IPRADerivations.Analysis.LinearAlgebra.Determinants.SpecialMatrices.GaussianScalarDiagonalDeterminant
import IPRADerivations.Analysis.Polynomials.Elimination.Vandermonde.GaussianVandermondeCompletionElimination
import IPRADerivations.Core.BinderTactics

/-! The scalar norm of a constant coefficient in the literal monic
quotient. Its multiplication matrix is diagonal because the original
cyclic orbit stays in the monomial basis up to the degree bound. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.RationalMonicConstantNorm

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianMonicCompanionAction (multiplication_matrix_cell)
open GaussianMonicCyclicBasis (basis orbit orbit_basis orbit_zero basis_slot)
open GaussianMonicOrbitCoordinates (stageCoordinates literal_stage_from_coordinates)
open GaussianMonicShiftedOrbit (weighted weighted_cell weighted_term_at)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape values subst_values)
open GaussianPolynomialMultiplicationMatrix (stage subst_stage stage_zero normalized_values_entry slot slot_range)
open GaussianRationalFiberVandermonde (delta)
open GaussianRationalHorner (qmul qmul_canonical)
open GaussianRationalMatrixFiniteSums (scalarDot)
open GaussianRationalMonicReduction (singleton singleton_lookup)
open GaussianRationalSyntheticBounds (natCode natCode_represents natCode_multiply natCode_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianScalarDeterminant (scalarCellsEqual scalarRowEqual scalar_det_congr evaluatedTable)
open RationalGaussianEmbedding (embed embed_multiply embed_one embed_congr scalarZero rational_cross)
open RationalMonicScalarNorm (norm norm_embedding embedded_matrix_matches_polynomial)
open RationalSupMetric (denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk _ t)
local notation "embRows" => RationalRowSpanGaussianEmbedding.matrix
local notation "atZero" => embed scalarZero

/-- The coefficient list evaluates to the constant `d`, written as a
scalar multiple of the coefficient vector of one. -/
def constantValues (G m x d : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶
    (entry (values (Syn.shift G) (Syn.shift m) (Syn.shift x)) (var 0) ≐
      qmul (basis (Syn.shift m) zero (var 0)) (Syn.shift d)))

ipra_subst constantValues [Syn.subst_shift,Syn.shift_subst,ConciseIPRA.PTm.subst_zero]

private theorem singleton_orbit (F m c x j d r : PTm n) (hr : Γ ⊢[PRAAx] lt r m) :
    Γ ⊢[PRAAx] cell (weighted F m c x one j (singleton d)) r zero ≐
      qmul (entry (orbit F m c x j) r) d := by
  refine (weighted_cell _ _ _ _ _ _ _ r hr).eqTrans ?_
  unfold scalarDot
  refine GaussianRationalFiniteSum.sum_singleton _ _ ?_ (qmul_canonical _ _)
  have idx : Γ ⊢[PRAAx] j+slot one zero ≐ j :=
    (congrAdd (.eqRefl j) (monus_self one)).eqTrans (add_zero j)
  have read : Γ ⊢[PRAAx] entry (orbit F m c x (j+slot one zero)) r ≐ entry (orbit F m c x j) r := by
    ipra_congr (entry (orbit (var 0) (var 1) (var 2) (var 3) (var 4)) (var 5) : PTm 6)
      with [.eqRefl F,.eqRefl m,.eqRefl c,.eqRefl x,idx,.eqRefl r]
  exact (weighted_term_at F m c x one j (singleton d) r zero hr (le_refl one)).eqTrans
    (qmul_congr read (singleton_lookup d))

private theorem stage_start (F G m x d : PTm n) (h : Γ ⊢[PRAAx] constantValues G m x d) :
    Γ ⊢[PRAAx] stageCoordinates F G m zero zero x one (singleton d) zero := by
  unfold stageCoordinates
  ipra_enter [hr] with [h] using [subst_constantValues,subst_values,subst_stage,
    GaussianMonicShiftedOrbit.subst_weighted,GaussianRationalMonicReduction.subst_singleton,
    ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]
  let F' := Syn.shift F
  let G' := Syn.shift G
  let m' := Syn.shift m
  let x' := Syn.shift x
  let d' := Syn.shift d
  let Δ := lt (var 0) m' :: Γ.map Fm.shift
  change Δ ⊢[PRAAx] constantValues G' m' x' d' at h
  change Δ ⊢[PRAAx] lt (var 0) m' at hr
  have s : Δ ⊢[PRAAx] entry (values G' m' x') (var 0) ≐ qmul (basis m' zero (var 0)) d' := by
    ipra_elim h at (var 0) with [hr] using [constantValues,GaussianMonicCyclicBasis.subst_basis,
      subst_values,subst_entry,GaussianRationalHorner.subst_qmul,ConciseIPRA.PTm.subst_zero]
  have start := GaussianPolynomialMonicCompanion.values_congr (stage_zero (Γ := Δ) F' G' m' zero zero)
    (.eqRefl m') (.eqRefl x')
  have first := Foundations.SequenceComposition.entry_congr start (.eqRefl (var 0))
  exact first.eqTrans ((normalized_values_entry G' m' (var 0) x' hr).eqTrans
    (s.eqTrans ((qmul_congr (orbit_zero F' m' zero x' (var 0) hr) (.eqRefl d')).eqSymm.eqTrans
      (singleton_orbit F' m' zero x' zero d' (var 0) hr).eqSymm)))

private theorem constant_matrix_cell (F G m x d r j : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m zero) (hG : Γ ⊢[PRAAx] rowShape G m zero)
    (h : Γ ⊢[PRAAx] constantValues G m x d) (hr : Γ ⊢[PRAAx] lt r m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (evaluatedTable (GaussianPolynomialMultiplicationMatrix.matrix F G m zero zero) m x) r j ≐
      cell (GaussianScalarDiagonalDeterminant.diagonal d m m) r j := by
  let s := slot m r
  have hs := slot_range m r hr
  have read := literal_stage_from_coordinates F G m zero zero x one (singleton d) j s hm hF hG
    (stage_start F G m x d h) hs
  have swapped : Γ ⊢[PRAAx] basis m j s ≐ basis m s j := by
    unfold basis
    exact GaussianVandermondeCompletionElimination.delta_congr (by ipra_ring) (.eqRefl m)
  have value := (orbit_basis F m zero x j s hm hF hj hs).eqTrans (swapped.eqTrans
    ((basis_slot m r j hr).eqTrans (GaussianVandermondeCompletionElimination.delta_symm j r)))
  have diag := (GaussianScalarDiagonalDeterminant.diagonal_lookup d m m r j hr hj).eqTrans
    (qmul_congr (.eqRefl _) (GaussianScalarDiagonalDeterminant.weight_upper d m r hr))
  exact (multiplication_matrix_cell F G m zero zero x r j hr hj).eqTrans
    (read.eqTrans ((singleton_orbit F m zero x j d s hs).eqTrans ((qmul_congr value (.eqRefl _)).eqTrans diag.eqSymm)))

private theorem scalar_det_at_constant (F G m x d : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m zero) (hG : Γ ⊢[PRAAx] rowShape G m zero)
    (h : Γ ⊢[PRAAx] constantValues G m x d) :
    Γ ⊢[PRAAx] GaussianScalarDeterminant.scalarDet
      (evaluatedTable (GaussianPolynomialMultiplicationMatrix.matrix F G m zero zero) m x) m ≐
      GaussianRationalReciprocal.power d m := by
  refine (scalar_det_congr _ _ _ ?_).eqTrans (GaussianScalarDiagonalDeterminant.diagonal_det d m m (le_refl _))
  unfold scalarCellsEqual scalarRowEqual
  ipra_enter [hr, hj] with [hm, hF, hG, h] using [subst_constantValues,subst_rowShape,subst_cell,
    GaussianScalarDeterminant.subst_evaluatedTable,GaussianPolynomialMultiplicationMatrix.subst_matrix,
    GaussianScalarDiagonalDeterminant.subst_diagonal,ConciseIPRA.PTm.subst_zero]
  exact GaussianRationalValueEquality.value_equal_of_code (constant_matrix_cell _ _ _ _ _ _ _ hm hF hG h hr hj)

private theorem natural_power (q m : PTm n) : Γ ⊢[PRAAx]
    GaussianRationalReciprocal.power (embed (natCode q)) m ≐ embed (natCode (pw q m)) := by
  let q' := Syn.shift q
  let P : Fm PTm (n+1) := GaussianRationalReciprocal.power (embed (natCode q')) (var 0) ≐
    embed (natCode (pw q' (var 0)))
  ipra_qfind_at m with P [P,q',RationalGaussianEmbedding.subst_embed,GaussianRationalSyntheticBounds.subst_natCode,
    GaussianRationalReciprocal.subst_power,subst_ap2]
  · exact (GaussianRationalReciprocal.power_zero _).eqTrans
      (embed_one.eqSymm.eqTrans (embed_congr (natCode_congr (pw_zero q).eqSymm)))
  · ipra_step [ih]
    exact (GaussianRationalReciprocal.power_succ _ _).eqTrans
      ((qmul_congr ih (.eqRefl _)).eqTrans ((embed_multiply _ _).eqSymm.eqTrans
        (embed_congr ((natCode_multiply _ _).eqTrans (natCode_congr (pw_succ _ _).eqSymm)))))

/-- In the original scalar norm program the norm of the constant
`q` is `q^m`. The coefficient test concerns the original quotient row. -/
theorem norm_of_natural_constant (F G m q : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m zero) (hG : Γ ⊢[PRAAx] rowShape G m zero)
    (constant : Γ ⊢[PRAAx] constantValues (embRows G m one) m atZero (embed (natCode q))) :
    Γ ⊢[PRAAx] RationalArithmetic.represents (norm F G m) (ZT.ofNat (pw q m)) one := by
  have agreement := embedded_matrix_matches_polynomial F G m (.andI hm (.andI hF hG))
  have left := (norm_embedding F G m).eqTrans (scalar_det_congr _ _ _ agreement)
  have form := scalar_det_at_constant (embRows F m one) (embRows G m one) m atZero (embed (natCode q)) hm
    (RationalBivariateGaussianEmbedding.embedded_row_shape F m zero)
    (RationalBivariateGaussianEmbedding.embedded_row_shape G m zero) constant
  let D := norm F G m
  let N := natCode (pw q m)
  have eq : Γ ⊢[PRAAx] RationalArgmin.rationalEq D N :=
    RationalGaussianEmbedding.rational_equal_of_embed _ _ (left.eqTrans (form.eqTrans (natural_power q m)))
  have cross := ZT.toZ_eq (rational_cross D N eq)
  have rep := ZT.toZ_eq (natCode_represents (Γ := Γ) (pw q m))
  apply RationalNormalForm.positive_integer_cancel (denominatorOf N) _ _ (RationalNormalForm.denominator_positive N)
  ipra_lc [RationalArithmetic.represents,N] 𝔞(denominatorOf D) * rep - cross

end LeanProofs.IPRA.Analysis.RationalMonicConstantNorm
