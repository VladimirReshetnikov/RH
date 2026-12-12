import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumCyclotomicAffineRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumQuadraticCyclotomicProduct

/-! Compute the two stored scalar coefficient tables for the
relative product, in the same chart used by the coordinate packet. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumQuadraticProductRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open CyclotomicProgramTable (cyclotomicDegree)
open GaussianCoefficientNameBounds (unit)
open GaussianPolynomialMonicCompanion (rowShape)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open RationalGaussianEmbedding (embed embed_negative embed_one scalarOne)
open TerminalVacuumCyclotomicAffineRows (affineRows affine_shape observation_affine)
open TerminalVacuumQuadraticCyclotomicProduct (observation remainder result error clock)
open TerminalVacuumQuadraticSpecialization (specialize product normFactor)
open TwistThetaOrdinaryGaussRows (gaussSum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def negativePrime (d : PTm n) := RationalArithmetic.negative (GaussianEuclideanDistanceName.fraction d one)

def constantRows (P d G H K L : PTm n) :=
  affineRows (remainder P G K) (remainder P H L) (negativePrime d) (cyclotomicDegree P)

def basisRows (P G H K L : PTm n) :=
  affineRows (remainder P G L) (remainder P H K) scalarOne (cyclotomicDegree P)

theorem product_shape (P d G H K L : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] rowShape (constantRows P d G H K L) (phi P) zero ⋏
      rowShape (basisRows P G H K L) (phi P) zero := by
  have e := CyclotomicExactDegree.cyclotomic_degree_phi P hP
  exact .andI
    (RationalPolynomialMonicHornerReductionGaussianEmbedding.row_shape_congr (.eqRefl _) e (.eqRefl _)
      (affine_shape _ _ _ _))
    (RationalPolynomialMonicHornerReductionGaussianEmbedding.row_shape_congr (.eqRefl _) e (.eqRefl _)
      (affine_shape _ _ _ _))

theorem result_read (P d p a G H K L : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] result P d p a G H K L ≐
      specialize (gaussSum d p) (observation P p a (constantRows P d G H K L))
        (observation P p a (basisRows P G H K L)) := by
  let m := cyclotomicDegree P
  let obs := observation P p a
  let r := remainder P
  let w := gaussSum d p
  have hm := CyclotomicCompositeValues.phi_degree_positive P hP
  have signed := embed_negative (Γ := Γ) (GaussianEuclideanDistanceName.fraction d one)
  have con : Γ ⊢[PRAAx] obs (constantRows P d G H K L) ≐
      qadd (obs (r G K)) (qmul (normFactor d) (obs (r H L))) :=
    (observation_affine (r G K) (r H L) (negativePrime d) m P p a hm).eqTrans
      (qadd_congr (.eqRefl _) (qmul_congr signed (.eqRefl _)))
  have one_mul_obs : Γ ⊢[PRAAx] qmul (embed scalarOne) (obs (r H K)) ≐ obs (r H K) := by
    have canonical : Γ ⊢[PRAAx] GaussianRationalHorner.canonical (obs (r H K)) :=
      GaussianRationalFiniteSum.sum_canonical _ _ _
    ipra_gauss_eq with [canonical,embed_one]
  have bas : Γ ⊢[PRAAx] obs (basisRows P G H K L) ≐ qadd (obs (r G L)) (obs (r H K)) :=
    (observation_affine (r G L) (r H K) scalarOne m P p a hm).eqTrans (qadd_congr (.eqRefl _) one_mul_obs)
  exact qadd_congr con.eqSymm (qmul_congr (.eqRefl w) bas.eqSymm)

/-- The product can be used in the same native chart at every
funded clock, with both output tables having the actual field degree. -/
theorem observed_product_rows (b d p a G H K L t : PTm n)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (class7 : Γ ⊢[PRAAx] rem d (num 8) ≐ num 7)
    (unitAct : Γ ⊢[PRAAx] gcd (succ b) a ≐ one)
    (late : Γ ⊢[PRAAx] le (clock (succ b) d G H K L t) p) :
    let P := succ b
    let w := gaussSum d p
    let C := constantRows P d G H K L
    let R := basisRows P G H K L
    Γ ⊢[PRAAx] rowShape C (phi P) zero ⋏ rowShape R (phi P) zero ⋏
      distanceBounded
        (qmul (specialize w (observation P p a G) (observation P p a H))
          (specialize w (observation P p a K) (observation P p a L)))
        (specialize w (observation P p a C) (observation P p a R)) (error P d H L) (unit t) := by
  intro P w C R
  have hP := Common.one_le_succ (Γ := Γ) b
  have shapes := product_shape P d G H K L hP
  exact .andI shapes.andE₁ (.andI shapes.andE₂
    (distance_congr (.eqRefl _) (result_read P d p a G H K L hP) (.eqRefl _) (.eqRefl _)
      (TerminalVacuumQuadraticCyclotomicProduct.observed_product b d p a G H K L t hd class7 unitAct late)))

#print axioms result_read
#print axioms observed_product_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumQuadraticProductRows
