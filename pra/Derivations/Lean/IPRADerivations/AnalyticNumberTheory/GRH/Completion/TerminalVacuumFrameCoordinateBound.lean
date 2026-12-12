import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumQuadraticSourceRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumQuadraticGaussBasis
import IPRADerivations.Analysis.Names.Scaling.GaussianNamedNaturalScale
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-! Uniform caps for the actual trace coordinates of the cyclotomic
power frame, computed from the already stored operands. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumFrameCoordinateBound

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open GaussianCoefficientNameBounds (unit)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianPolynomialMonicCompanion (rowShape)
open GaussianRationalDistanceOrder (distance_symmetric)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (bounded distanceBounded qnegative qsub)
open GaussianRationalNaturalScale (natScale_as_product)
open GaussianRationalReciprocal (bound_congr bounded_negative bounded_product bounded_product_one)
open GaussianUniformFiniteSumBound (summandsBounded subst_summandsBounded uniform_sum_bound summand_bound_at)
open TerminalVacuumCyclotomicPowers (cap)
open TerminalVacuumQuadraticCoordinate (body data mixed_caps specialized_eq matrixValue)
open TerminalVacuumRamanujanMobius (unit_at trace)
open TerminalVacuumRamanujanSchedule (phase)
open TerminalVacuumRamanujanTrace (observed)
open TerminalVacuumZetaCoordinate (arithmetic coordinate exponent exactBody numerator subst_arithmetic)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_cap {m : ℕ} (σ : Fin n → PTm m) : Syn.subst σ (cap : PTm n) = (cap : PTm m) := by
  simp only [cap,pw,subst_ap2,PTm.subst_num]

private theorem trace_bound (p P k : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] bounded (trace p P k) (P*cap) one := by
  refine uniform_sum_bound _ P _ cap one (le_refl one) ?_
  unfold summandsBounded
  ipra_enter [_hi] with [hP] using [TerminalVacuumRamanujanMobius.subst_data,subst_cap,one]
  ipra_scope i sh Δ
  let P' := sh P
  let k' := sh k
  let p' := sh p
  let r := rem (k'*succ i) P'
  let e := eqb (gcd (succ i) P') one
  have hr := le_of_lt (div_mod_at (x := k'*succ i) (Common.pos_of_one_le hP)).andE₂
  have point := CharacterRootWrappedProduct.root_sample_bounded p' P' r hP hr
  have weight := GaussianNamedNaturalScale.natural_point_bound (Γ := Δ) e
  have term := bounded_product_one weight point
  have reduced : Δ ⊢[PRAAx] le (e*cap) cap :=
    le_congr (.eqRefl _) (one_mul cap) (mul_le_mul_right cap (Common.eqb_le_one _ _))
  have step := GaussianCoefficientNameBounds.bounded_radius_mono_one reduced term
  simpa only [subst_cap,P',k',p',i,sh,Syn.shift] using
    bound_congr ((unit_at p' P' k' i).eqTrans (natScale_as_product e _)).eqSymm (.eqRefl _) (.eqRefl _) step

private theorem arithmetic_bound (P k i : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] bounded (arithmetic P k i) (P*cap+one) one := by
  let E := exponent P k i
  let S := trace (phase P zero) P E
  let A := arithmetic P k i
  have near := distance_symmetric _ _ _ _ (GaussianCoefficientNameBounds.unit_positive zero) (observed P E zero hP)
  have normalized : Γ ⊢[PRAAx] bounded (qsub A S) one one :=
    bound_congr (.eqRefl _) (.eqRefl _) (pw_zero two) near
  have raw := GaussianRationalPowerDifference.bounded_sum_one
    (trace_bound (phase P zero) P E hP) normalized
  have read : Γ ⊢[PRAAx] qadd S (qsub A S) ≐ A := by
    ipra_gauss_eq with [GaussianRationalMetric.qsub_canonical
      (GaussianRationalNaturalScale.naturalPoint (TerminalVacuumRamanujanTrace.part true P E))
      (GaussianRationalNaturalScale.naturalPoint (TerminalVacuumRamanujanTrace.part false P E))] using [A,arithmetic]
  exact bound_congr read (.eqRefl _) (.eqRefl _) raw

/-- Coordinates in the actual power frame have a uniform cap from
the coefficient radius and the length of the input polynomial. -/
theorem coordinate_bound (f : PTm 2) (P k N x B : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (coeff : Γ ⊢[PRAAx] summandsBounded f N x B one) :
    Γ ⊢[PRAAx] bounded (coordinate f P k N x) (N*B*(cap+one)) one := by
  let M := P*cap+one
  have pre : Γ ⊢[PRAAx] bounded (numerator f P k N x) (N*(B*M)) one := by
    refine uniform_sum_bound _ N _ (B*M) one (le_refl one) ?_
    unfold summandsBounded
    ipra_enter [hi] with [hP,coeff] using [M,subst_cap,subst_summandsBounded,
      TerminalVacuumZetaCoordinate.subst_data,one]
    ipra_scope i sh Δ
    have read : Δ ⊢[PRAAx] inst2 (exactBody f) i (TerminalVacuumZetaCoordinate.data (sh P) (sh k) (sh x)) ≐
        qmul (inst2 f i (sh x)) (arithmetic (sh P) (sh k) i) := by
      ipra_eval [exactBody,TerminalVacuumZetaCoordinate.data,subst_arithmetic]
      exact GaussianRationalSyntheticDivision.qmul_congr (congrInst2 f (.eqRefl _) (snd_pair _ _)) (.eqRefl _)
    simpa only [M,subst_cap,i,sh,Syn.shift] using bound_congr read.eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_product_one (summand_bound_at f (sh N) (sh x) (sh B) one i coeff hi)
        (arithmetic_bound (sh P) (sh k) i hP))
  have factor := bounded_negative (radiusPoint one P) one P hP (radius_bounded one P hP)
  have core := bounded_product _ _ _ _ _ _ hP (le_refl one) factor pre
  ipra_radius_mono core with [hP] using [coordinate,M]

/-- Substitute the literal Gauss basis and the actual degree to bound
the specialized multiplication-matrix coordinate. -/
theorem matrix_coordinate_bound (b d G H k p : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hG : Γ ⊢[PRAAx] rowShape G (phi (succ b)) zero)
    (hH : Γ ⊢[PRAAx] rowShape H (phi (succ b)) zero)
    (hk : Γ ⊢[PRAAx] le k (succ b)) :
    let P := succ b
    let w := TwistThetaOrdinaryGaussRows.gaussSum d p
    Γ ⊢[PRAAx] bounded (matrixValue G H P k w)
      (phi P*TerminalVacuumQuadraticCoordinate.cap G H P (TerminalVacuumQuadraticGaussBasis.radius d)*(cap+one)) one := by
  intro P w
  have positive := Common.one_le_succ (Γ := Γ) b
  have c := mixed_caps G H P w _ positive (TerminalVacuumQuadraticGaussBasis.gauss_bound d p hd)
  exact bound_congr (specialized_eq b G H k w hG hH hk) (.eqRefl _) (.eqRefl _)
    (coordinate_bound body P k (phi P) (data G H P w) _ positive c)

/-- No additional row-shape or magnitude premise is needed when
reading the coordinate directly from the stored quadratic source table. -/
theorem source_coordinate_bound (b d T k p : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hk : Γ ⊢[PRAAx] le k (succ b)) :
    let P := succ b
    let w := TwistThetaOrdinaryGaussRows.gaussSum d p
    let G := TerminalVacuumQuadraticSourceRows.constantRows T P
    let H := TerminalVacuumQuadraticSourceRows.basisRows T P
    Γ ⊢[PRAAx] bounded (matrixValue G H P k w)
      (phi P*TerminalVacuumQuadraticCoordinate.cap G H P (TerminalVacuumQuadraticGaussBasis.radius d)*(cap+one)) one :=
  matrix_coordinate_bound b d _ _ k p hd (TerminalVacuumQuadraticSourceRows.component_shape _ _ _)
    (TerminalVacuumQuadraticSourceRows.component_shape _ _ _) hk

#print axioms coordinate_bound
#print axioms matrix_coordinate_bound
#print axioms source_coordinate_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumFrameCoordinateBound
