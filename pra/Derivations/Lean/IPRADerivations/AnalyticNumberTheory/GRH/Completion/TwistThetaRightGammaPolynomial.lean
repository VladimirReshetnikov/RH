import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightMellinPolynomial
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightCommonQuadrature

/-! A stored Gamma polynomial using the exact compact time grid and the
same affine Mellin Taylor rows as the ordinary detector polynomials. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightGammaPolynomial

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianAffineExponentialFold (polynomialFold polynomial_fold_evaluation polynomial_fold_length
  rowValue valueFold value_at)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianEulerIntegrandName (coefficient)
open GaussianGammaEulerHeadShift (shifted)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum sum_multiply multiplyBody)
open GaussianRationalHorner (evaluate qmul positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open TwistThetaGaussianParityVariation (sample subst_sample)
open TwistThetaMellinAffinePower (centered)
open TwistThetaMellinFrozenPower (precision cutoff)
open TwistThetaRightCommonInterval (fineStart)
open TwistThetaRightCommonQuadrature (compactQuadrature)
open TwistThetaRightCompactVariation (integrand subst_integrand)
open TwistThetaRightMellinPolynomial (rowBody rowData polynomial_row_at cell_distance logCap log_at_le_cap)
open TwistThetaRightNamedKernel (namedCell namedBody namedData named_at subst_namedData)
open TwistThetaRightRefinement (suffix meshBody meshData meshValue mesh_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def gammaSlice (start H V j p z M L r : PTm n) : PTm n :=
  polynomialFold (offB rowBody) (cutoff M L r) H (pairT start (rowData zero V j p z M L r))

def compactGammaPolynomial (C W E T V j p z M L r : PTm n) : PTm n :=
  let S := fineStart C W
  gammaSlice S (monus (E*T) one*S) V j p z M L r

theorem compact_gamma_length (C W E T V j p z M L r : PTm n) :
    Γ ⊢[PRAAx] Foundations.SequenceComposition.length (compactGammaPolynomial C W E T V j p z M L r) ≐
      succ (cutoff M L r) :=
  polynomial_fold_length _ _ _ _

private theorem singleton_cell_at (i V j p z r w B : PTm n) :
    let x := meshData one V j p z r (shifted w B) B
    let m := radiusPoint one V
    Γ ⊢[PRAAx] qmul m (inst2 meshBody i x) ≐ namedCell i zero V j p z r w B := by
  intro x m
  let a := succ i
  let u := TwistThetaRightPhase.rawPhase r (shifted w B) B a V
  let g := sample a V j z p
  have unpack := mesh_at (Γ := Γ) i one V j p z r (shifted w B) B
  have time : Γ ⊢[PRAAx] meshValue i one V j p z r (shifted w B) B ≐ qmul u g := by
    change Γ ⊢[PRAAx] integrand r p (shifted w B) B (one*a) V j z ≐
      integrand r p (shifted w B) B a V j z
    ipra_congr (integrand (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
      with [.eqRefl r,.eqRefl p,.eqRefl (shifted w B),.eqRefl B,one_mul a,.eqRefl V,.eqRefl j,.eqRefl z]
      using [subst_integrand]
  have sampleRead : Γ ⊢[PRAAx] g ≐ sample (succ zero*a) V j z p := by
    ipra_congr (sample (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [(one_mul a).eqSymm,.eqRefl V,.eqRefl j,.eqRefl z,.eqRefl p] using [subst_sample]
  exact (qmul_congr (.eqRefl m) (unpack.eqTrans time)).eqTrans
    ((qmul_associative m u g).eqSymm.eqTrans (qmul_congr (.eqRefl _) sampleRead))

/-- The singleton compact quadrature is the sum of the exact weighted
native rows, with the original offset and observation clocks. -/
theorem singleton_suffix_read (S H V j p z r w B : PTm n) :
    Γ ⊢[PRAAx] suffix one S H V j p z r (shifted w B) B ≐
      sum (offB namedBody) H (pairT S (namedData zero V j p z r w B)) := by
  let a := radiusPoint one V
  let x := pairT S (meshData one V j p z r (shifted w B) B)
  let f := offB meshBody
  refine (sum_multiply f a H x).eqSymm.eqTrans ?_
  ipra_qsum_congr [_hi] using [a, x, f, subst_namedData, TwistThetaRightRefinement.subst_meshData,
    GaussianGammaEulerHeadShift.subst_shifted, GaussianDominantPairAlgebra.subst_radiusPoint]
  ipra_scope i sh Δ
  exact (singleton_cell_at (Γ := Δ) (sh S+i) (sh V) (sh j) (sh p) (sh z) (sh r) (sh w) (sh B)).eqTrans
    (named_at (sh S+i) zero (sh V) (sh j) (sh p) (sh z) (sh r) (sh w) (sh B)).eqSymm

/-- Replace the exact original singleton column on a consecutive part of
the positive time grid by a stored polynomial at the same centered point.
The starting address is retained literally, including its right-endpoint
convention. -/
theorem gamma_slice_distance (S H cap V j p z M L r w B : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hV : Γ ⊢[PRAAx] le one V) (hj : Γ ⊢[PRAAx] le j one)
    (disk : Γ ⊢[PRAAx] bounded (coefficient (shifted w B) B) M one)
    (room : Γ ⊢[PRAAx] le (S+H) cap) (logs : Γ ⊢[PRAAx] le (logCap cap V) L) :
    Γ ⊢[PRAAx] distanceBounded (suffix one S H V j p z (precision M r) (shifted w B) B)
      (evaluate (gammaSlice S H V j p z M L r) (centered (shifted w B) B)) (H*num 3) (V*unit r) := by
  let a := radiusPoint one V
  let x := pairT S (meshData one V j p z (precision M r) (shifted w B) B)
  let f := multiplyBody (offB meshBody)
  let d := cutoff M L r
  let y := pairT S (rowData zero V j p z M L r)
  let q := centered (shifted w B) B
  have den := positive_product _ _ hV (unit_positive r)
  have dist : Γ ⊢[PRAAx] distanceBounded (sum f H (pairT a x)) (valueFold (offB rowBody) d H y q)
      (H*num 3) (V*unit r) := by
    ipra_qsum_dist [hi] with [hB, hV, hj, disk, room, logs, den]
      using [a, x, f, d, y, q, valueFold, Syn.shift]
    ipra_scope i sh Δ
    let u := sh S+i
    let d' := cutoff (sh M) (sh L) (sh r)
    let Y := rowData zero (sh V) (sh j) (sh p) (sh z) (sh M) (sh L) (sh r)
    let Q := centered (shifted (sh w) (sh B)) (sh B)
    have inRange : Δ ⊢[PRAAx] lt u (sh cap) :=
      le_trans (le_congr (add_succ (sh S) i) (.eqRefl _) (add_le_add_left (sh S) hi)) room
    have budget := le_trans (log_at_le_cap (sh cap) (sh V) u inRange) logs
    have close := cell_distance u zero (sh V) (sh j) (sh p) (sh z) (sh M) (sh L) (sh r)
      (sh w) (sh B) hB hV hj disk budget
    have src := singleton_cell_at (Γ := Δ) u (sh V) (sh j) (sh p) (sh z) (precision (sh M) (sh r)) (sh w) (sh B)
    have row := (inst2_offB_pair (Γ := Δ) rowBody i (sh S) Y).eqTrans
      (polynomial_row_at u zero (sh V) (sh j) (sh p) (sh z) (sh M) (sh L) (sh r))
    have value := (value_at (Γ := Δ) (offB rowBody) d' (pairT (sh S) Y) Q i).eqTrans
      (by ipra_congr (rowValue (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl d',row,.eqRefl Q])
    exact distance_congr src.eqSymm value.eqSymm (.eqRefl _) (.eqRefl _) close
  exact distance_congr (sum_multiply (offB meshBody) a H x) (polynomial_fold_evaluation (offB rowBody) d H y q).eqSymm
    (.eqRefl _) (.eqRefl _) dist

/-- The exact compact Gamma quadrature and its stored polynomial use
one mesh and the same Gaussian sample clock. -/
theorem compact_gamma_polynomial_distance (C W E T V j p z M L r w B cap : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hV : Γ ⊢[PRAAx] le one V) (hj : Γ ⊢[PRAAx] le j one)
    (disk : Γ ⊢[PRAAx] bounded (coefficient (shifted w B) B) M one)
    (room : Γ ⊢[PRAAx] le (fineStart C W+monus (E*T) one*fineStart C W) cap)
    (logs : Γ ⊢[PRAAx] le (logCap cap V) L) :
    Γ ⊢[PRAAx] distanceBounded (compactQuadrature C W E T V j p z (precision M r) w B)
      (evaluate (compactGammaPolynomial C W E T V j p z M L r) (centered (shifted w B) B))
      ((monus (E*T) one*fineStart C W)*num 3) (V*unit r) :=
  gamma_slice_distance _ _ cap V j p z M L r w B hB hV hj disk room logs

#print axioms compact_gamma_length
#print axioms gamma_slice_distance
#print axioms compact_gamma_polynomial_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightGammaPolynomial
