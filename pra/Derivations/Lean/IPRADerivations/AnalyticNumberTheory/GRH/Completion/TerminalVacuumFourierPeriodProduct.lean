import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumFourierBasisRelation

/-! Realize the two period rows as multiplication in the original
quadratic embedding, with a computed cofinal residual. -/

set_option autoImplicit false
set_option maxHeartbeats 290000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumFourierPeriodProduct

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (normSq normSq_code)
open GaussianRationalHorner (ofGaussian qadd qmul canonical_unique ofGaussian_represents ofGaussian_canonical)
open GaussianRationalMetric (bounded distanceBounded bounded_of_same_denominator qsub)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_sq)
open RationalGaussianEmbedding (embed native embed_canonical embed_from_representation)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open TerminalVacuumFourierPeriodRows (actionLeft actionRight basisConstant)
open TerminalVacuumFourierTorsionCoordinate (integralBasis)
open TerminalVacuumPeriodRows (rowAt)
open TerminalVacuumQuadraticGaussSquare (squareClock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def value (w D : PTm n) (a b : ZT n) :=
  qadd (embed (normalize a D)) (qmul w (embed (normalize b D)))

def product (d w D : PTm n) (a b x y : ZT n) :=
  value w D (rowAt false a b (actionLeft false) (actionRight false d) x y)
    (rowAt true a b (actionLeft true) (actionRight true d) x y)

private def rawScalar (a : ZT n) (D : PTm n) := ofGaussian (native a) D

private theorem scalar_read (a : ZT n) (D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] embed (normalize a D) ≐ rawScalar a D :=
  canonical_unique _ _ _ _ (embed_canonical _) (ofGaussian_canonical _ _ hD) hD
    (embed_from_representation _ _ _ (normalize_preserves_value _ _ hD)) (ofGaussian_represents _ _ hD)

private theorem raw_residual (d w D : PTm n) (a b x y : ZT n) (hD : Γ ⊢[PRAAx] le one D) :
    let val := fun (E : PTm n) (u v : ZT n) => qadd (rawScalar u E) (qmul w (rawScalar v E))
    Γ ⊢[PRAAx] qsub (qmul (val D a b) (val one x y))
      (val D (rowAt false a b (actionLeft false) (actionRight false d) x y)
        (rowAt true a b (actionLeft true) (actionRight true d) x y)) ≐
      qmul (rawScalar (b*y) D) (qsub (qmul w w) (qsub w (naturalPoint (basisConstant d)))) := by
  intro val
  simp only [val,rowAt,TerminalVacuumPeriodAction.row,actionLeft,actionRight,Bool.false_eq_true,if_false,if_true]
  ipra_gauss_eq with [hD] using [rawScalar,native,naturalPoint]

private theorem residual (d w D : PTm n) (a b x y : ZT n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] qsub (qmul (value w D a b) (value w one x y)) (product d w D a b x y) ≐
      qmul (embed (normalize (b*y) D)) (qsub (qmul w w) (qsub w (naturalPoint (basisConstant d)))) := by
  have read (E : PTm n) (u v : ZT n) (hE : Γ ⊢[PRAAx] le one E) :
      Γ ⊢[PRAAx] value w E u v ≐ qadd (rawScalar u E) (qmul w (rawScalar v E)) :=
    qadd_congr (scalar_read u E hE) (qmul_congr (.eqRefl _) (scalar_read v E hE))
  have x₀ := read D a b hD
  have x₁ := read one x y (le_refl one)
  have x₂ := read D (rowAt false a b (actionLeft false) (actionRight false d) x y)
    (rowAt true a b (actionLeft true) (actionRight true d) x y) hD
  exact (qsub_congr (qmul_congr x₀ x₁) x₂).eqTrans
    ((raw_residual d w D a b x y hD).eqTrans (qmul_congr (scalar_read (b*y) D hD).eqSymm (.eqRefl _)))

private theorem scalar_bound (D : PTm n) (a : ZT n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] bounded (embed (normalize a D)) (zabs a) D := by
  have norm : Γ ⊢[PRAAx] normSq (native a) ≐ zabs a*zabs a := by
    apply deriveNat
    rw [native,normSq_code,zabs_sq]
    simp [ZT.toZ_ofNat,pow_two]
  exact bounded_of_same_denominator hD
    (embed_from_representation _ _ _ (normalize_preserves_value _ _ hD))
    (le_congr norm.eqSymm (.eqRefl _) (le_refl _))

/-- The rational action rows approximate the actual complex product
with the literal sampled quadratic basis. The coefficient of the basis
defect is the computable product of the two second coordinates. -/
theorem observed_product (d p D E : PTm n) (a b x y : ZT n)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (class7 : Γ ⊢[PRAAx] rem d (num 8) ≐ num 7)
    (hD : Γ ⊢[PRAAx] le one D) (hE : Γ ⊢[PRAAx] le one E)
    (late : Γ ⊢[PRAAx] le (squareClock d E) p) :
    let w := integralBasis d p
    Γ ⊢[PRAAx] distanceBounded (qmul (value w D a b) (value w one x y))
      (product d w D a b x y) (zabs (b*y)) (D*(num 4*E)) := by
  intro w
  have hfour : Γ ⊢[PRAAx] le one (num 4*E) := Common.one_le_mul _ _ (by ipra_le!) hE
  have close := TerminalVacuumFourierBasisRelation.relation_at d p E hd class7 hE late
  have scaled := bounded_product _ _ (zabs (b*y)) D one (num 4*E) hD hfour (scalar_bound D (b*y) hD) close
  exact bound_congr (residual d w D a b x y hD).eqSymm (Common.mul_one_right _) (.eqRefl _) scaled

#print axioms observed_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumFourierPeriodProduct
