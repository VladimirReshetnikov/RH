import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGammaHighTimeNorm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGammaLowTimeNorm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightGammaPolynomial
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Analysis.Series.ReciprocalSquares.GaussianReciprocalSquareInterval

/-! The exact positive-time Gamma row sum has a constant norm cap on
every strip window containing time one. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGammaCompactNorm

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (re subst_re)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianGammaEulerHeadShift (shifted subst_shifted)
open GaussianRationalFiniteSum (sum sum_index_congr)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded)
open GaussianRationalPowerDifference (bounded_sum_one)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianReciprocalSquareInterval (scaledRowsBoundedOn scaled_tail_bound_on)
open TwistThetaGammaHighTimeNorm (high_gamma_cell_norm)
open TwistThetaGammaLowTimeNorm (low_gamma_cell_norm)
open TwistThetaRightCommonInterval (fineStart)
open TwistThetaRightCommonQuadrature (compactQuadrature)
open TwistThetaRightGammaPolynomial (singleton_suffix_read)
open TwistThetaRightNamedKernel (namedBody namedData named_at subst_namedData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem low_sum_bound (S L V p z r w R B : PTm n)
    (hR : Γ ⊢[PRAAx] GaussianEulerLowerPowerCoefficients.source (shifted w B) R B two)
    (hV : Γ ⊢[PRAAx] le one V) (endIndex : Γ ⊢[PRAAx] le (S+L) V) :
    Γ ⊢[PRAAx] bounded (sum (offB namedBody) L (pairT S (namedData zero V one p z r w B))) (num 4) one := by
  let x := pairT S (namedData zero V one p z r w B)
  have rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
      bounded (inst2 (offB namedBody) (var 0) (Syn.shift x)) (Syn.shift (num 4)) (Syn.shift V)) := by
    ipra_enter [hi] with [hR, hV, endIndex] using [x, subst_namedData, subst_shifted,
      GaussianEulerLowerPowerCoefficients.subst_source]
    ipra_scope i sh Δ shifting [S, V, p, z, r, w, R, B]
    have fits : Δ ⊢[PRAAx] le (succ (S'+i)) V' :=
      le_trans (le_congr (add_succ S' i) (.eqRefl _) (add_le_add_left S' hi)) endIndex
    have line := low_gamma_cell_norm (S'+i) V' p' z' r' w' R' B' hR hV fits
    have read := (inst2_offB_pair (Γ := Δ) namedBody i S' (namedData zero V' one p' z' r' w' B')).eqTrans
      (named_at (S'+i) zero V' one p' z' r' w' B')
    exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) line
  have paid : Γ ⊢[PRAAx] le (L*num 4*one) (num 4*V) :=
    le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (num 4) (le_trans (le_add_left L S) endIndex))
  exact bounded_radius_mono _ _ _ _ _ hV (le_refl one) paid
    (QSumTactics.qsum_bounded (offB namedBody) L x (num 4) V hV rows)

private theorem high_sum_bound (H V p z r w R B : PTm n)
    (hR : Γ ⊢[PRAAx] GaussianEulerUpperPowerCoefficients.source w R B)
    (hV : Γ ⊢[PRAAx] le one V) (right : Γ ⊢[PRAAx] zle (re w) (ZT.ofNat B)) :
    Γ ⊢[PRAAx] bounded (sum (offB namedBody) H (pairT V (namedData zero V one p z r w B))) (num 13) one := by
  let x := pairT V (namedData zero V one p z r w B)
  have rows : Γ ⊢[PRAAx] scaledRowsBoundedOn (offB namedBody) V H (num 13*V) one x := by
    unfold scaledRowsBoundedOn
    ipra_enter [_hi] with [hR, hV, right] using [x, subst_namedData, subst_re,
      GaussianEulerUpperPowerCoefficients.subst_source]
    ipra_scope i sh Δ shifting [V, p, z, r, w, R, B]
    have fits : Δ ⊢[PRAAx] le V' (succ (V'+i)) := le_trans (le_add_right V' i) (le_succ_self _)
    have line := high_gamma_cell_norm (V'+i) V' p' z' r' w' R' B' hR hV right fits
    have read := (inst2_offB_pair (Γ := Δ) namedBody i V' (namedData zero V' one p' z' r' w' B')).eqTrans
      (named_at (V'+i) zero V' one p' z' r' w' B')
    exact bound_congr read.eqSymm (.eqRefl _) (one_mul _).eqSymm line
  have paid : Γ ⊢[PRAAx] le (num 13*V*one) (num 13*(one*V)) := by ipra_le!
  exact bounded_radius_mono _ _ _ _ _ (positive_product one V (le_refl one) hV) (le_refl one) paid
    (scaled_tail_bound_on _ V H (num 13*V) one x hV (le_refl one) rows)

/-- The literal positive mesh ending at or after time one has one unit-time
cut. The low and high contributions cost at most four and thirteen. -/
theorem named_segment_norm (S L H V p z r w R B : PTm n)
    (hLow : Γ ⊢[PRAAx] GaussianEulerLowerPowerCoefficients.source (shifted w B) R B two)
    (hHigh : Γ ⊢[PRAAx] GaussianEulerUpperPowerCoefficients.source w R B)
    (hV : Γ ⊢[PRAAx] le one V) (right : Γ ⊢[PRAAx] zle (re w) (ZT.ofNat B))
    (cut : Γ ⊢[PRAAx] S+L ≐ V) :
    Γ ⊢[PRAAx] bounded (sum (offB namedBody) (L+H) (pairT S (namedData zero V one p z r w B))) (num 17) one := by
  let y := namedData zero V one p z r w B
  let f := offB namedBody
  have lo := low_sum_bound S L V p z r w R B hLow hV
    (le_congr cut.eqSymm (.eqRefl _) (le_refl V))
  have hi := high_sum_bound H V p z r w R B hHigh hV right
  have highRead : Γ ⊢[PRAAx] sum (offB f) H (pairT L (pairT S y)) ≐ sum f H (pairT V y) := by
    ipra_qsum_congr [_hi] with [cut] using [y, subst_namedData]
    ipra_scope i sh Δ
    have address : Δ ⊢[PRAAx] sh S+(sh L+i) ≐ sh V+i :=
      (by ipra_ring : Δ ⊢[PRAAx] sh S+(sh L+i) ≐ (sh S+sh L)+i).eqTrans (congrAdd cut (.eqRefl i))
    exact congrInst2 namedBody address (.eqRefl (namedData zero (sh V) one (sh p) (sh z) (sh r) (sh w) (sh B)))
  have split := (GaussianRationalMatrixFiniteSums.sum_split f L H (pairT S y)).eqTrans
    (qadd_congr (.eqRefl _) highRead)
  exact bound_congr split.eqSymm (by ipra_ring) (.eqRefl _) (bounded_sum_one lo hi)

#print axioms named_segment_norm

/-- The native compact Gamma quadrature on the shared mesh is uniformly
bounded by seventeen throughout the centered strip. -/
theorem compact_gamma_norm (C W E T V p z r w R B : PTm n)
    (hLow : Γ ⊢[PRAAx] GaussianEulerLowerPowerCoefficients.source (shifted w B) R B two)
    (hHigh : Γ ⊢[PRAAx] GaussianEulerUpperPowerCoefficients.source w R B)
    (hE : Γ ⊢[PRAAx] le one E) (hT : Γ ⊢[PRAAx] le one T) (hV : Γ ⊢[PRAAx] le one V)
    (right : Γ ⊢[PRAAx] zle (re w) (ZT.ofNat B)) (mesh : Γ ⊢[PRAAx] V ≐ E*fineStart C W) :
    Γ ⊢[PRAAx] bounded (compactQuadrature C W E T V one p z r w B) (num 17) one := by
  let S := fineStart C W
  let J := monus (E*T) one*S
  let L := monus V S
  let H := monus (S+J) V
  have lower : Γ ⊢[PRAAx] le S V :=
    le_congr (one_mul S) mesh.eqSymm (mul_le_mul_right S hE)
  have atOne : Γ ⊢[PRAAx] S+L ≐ V := (eq_add_of_le lower).eqSymm
  have hET := positive_product E T hE hT
  have endRead : Γ ⊢[PRAAx] S+J ≐ T*V := by
    have start : Γ ⊢[PRAAx] S+J ≐ (one+monus (E*T) one)*S := by unfold J; ipra_ring
    exact start.eqTrans ((congrMul (eq_add_of_le hET).eqSymm (.eqRefl S)).eqTrans
      ((by ipra_ring : Γ ⊢[PRAAx] (E*T)*S ≐ T*(E*S)).eqTrans (congrMul (.eqRefl T) mesh.eqSymm)))
  have upper : Γ ⊢[PRAAx] le V (S+J) :=
    le_congr (one_mul V) endRead.eqSymm (mul_le_mul_right V hT)
  have cut : Γ ⊢[PRAAx] J ≐ L+H := by
    apply add_left_cancel (a := S)
    exact (eq_add_of_le upper).eqTrans
      ((congrAdd atOne.eqSymm (.eqRefl H)).eqTrans (add_assoc S L H))
  have native := singleton_suffix_read (Γ := Γ) S J V one p z r w B
  have changeCount := sum_index_congr (offB namedBody) cut (.eqRefl (pairT S (namedData zero V one p z r w B)))
  exact bound_congr (native.eqTrans changeCount).eqSymm (.eqRefl _) (.eqRefl _)
    (named_segment_norm S L H V p z r w R B hLow hHigh hV right atOne)

#print axioms compact_gamma_norm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGammaCompactNorm
