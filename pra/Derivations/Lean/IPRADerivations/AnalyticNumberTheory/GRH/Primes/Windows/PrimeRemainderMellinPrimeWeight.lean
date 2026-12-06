import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderMellinDirichletPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderEulerWeightReadback
import IPRADerivations.Analysis.Euler.Integration.Decay.Damping.GaussianEulerWeightedHalfDecay

/-! The arithmetic coefficient of the finite Mellin Dirichlet atom
is the original sampled twisted Mangoldt weight used in the Euler code. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderMellinPrimeWeight

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (Lam)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (wt)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_multiply radius_congr radius_represents)
open GaussianEulerWeightedHalfDecay (radius_embedding radius_rescale)
open GaussianRationalHorner (qmul canonical_unique ofGaussian_canonical represents_congr)
open GaussianRationalNaturalScale (naturalPoint natural_point_represents)
open GaussianRationalSyntheticDivision (qmul_congr)
open PrimeRemainderEulerWeightReadback (mangoldt_at_factorial)
open PrimeRemainderGeometricHinge (arithmeticCoefficient)
open PrimeRemainderHarmonicBound (SmoothingData twistedResidue)
open PrimeRemainderMellinPrimeRows (primeRow sourceMass)
open RetainedEulerWeightedProduct (logWeight)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem arithmetic_at (s : SmoothingData) (i x : PTm n) :
    inst2 (arithmeticCoefficient s) i x =
      twistedResidue (scalarAt s.twist x) (scalarAt s.modulus x) i*
      Lam wt i (pairT (scalarAt s.mesh x) (fact (scalarAt s.horizon x)))*
      quo (fact (scalarAt s.cutoff x)) i := by
  change Syn.subst ![i,x] (arithmeticCoefficient s) = _
  simp only [arithmeticCoefficient,twistedResidue,subst_inst2,scalarAt,
    PTm.subst_mul,PTm.subst_monus,PTm.subst_add,subst_ap2,subst_eqb,subst_pairT,
    Syn.subst_var,Syn.subst_subst,PTm.subst_succ,PTm.subst_zero,
    Matrix.cons_val_zero,Matrix.cons_val_one]

private theorem natural_radius (k : PTm n) : Γ ⊢[PRAAx] radiusPoint k one ≐ naturalPoint k := by
  have side : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (ComplexLogarithmRemainder.scale k ComplexLogarithmRemainder.oneCode)
      (radiusNumerator k) := by
    apply GaussianRootAlgebra.equal_of_values <;>
      simp only [radiusNumerator, GaussianRootAlgebra.re_scale, GaussianRootAlgebra.im_scale,
        GaussianRootAlgebra.re_one, GaussianRootAlgebra.im_one,
        ComplexLogarithmRemainder.eval_re_code, ComplexLogarithmRemainder.eval_im_code, ZT.toZ_ofNat]
    all_goals try ipra_simps
    all_goals ring
  exact canonical_unique _ _ _ one (ofGaussian_canonical _ _ (le_refl _)) (ofGaussian_canonical _ _ (le_refl _))
    (le_refl _) (radius_represents k one (le_refl _))
    (represents_congr (.eqRefl _) side (.eqRefl _) (natural_point_represents k))

/-- Remove the source factorial at a positive original prime index
and read the exact original Euler sampled Mangoldt coefficient. -/
theorem normalized_prime_at_euler_clock (s : SmoothingData) (l i x : PTm n)
    (hi : Γ ⊢[PRAAx] le one i) (hX : Γ ⊢[PRAAx] le i (scalarAt s.cutoff x))
    (mesh : Γ ⊢[PRAAx] scalarAt s.mesh x ≐ GammaEulerConstantName.mesh l)
    (hL : Γ ⊢[PRAAx] le (GammaEulerConstantName.mesh l*i) (scalarAt s.horizon x)) :
    Γ ⊢[PRAAx] primeRow s i x ≐
      qmul (naturalPoint (twistedResidue (scalarAt s.twist x) (scalarAt s.modulus x) i)) (logWeight l i) := by
  let K := scalarAt s.cutoff x
  let L := scalarAt s.horizon x
  let F := fact L
  let M := GammaEulerConstantName.mesh l
  let C := twistedResidue (scalarAt s.twist x) (scalarAt s.modulus x) i
  let A := Lam wt i (pairT M F)
  let Q := quo (fact K) i
  have hK : Γ ⊢[PRAAx] le one (fact K) := GammaEulerMesh.factorial_positive K
  have hF : Γ ⊢[PRAAx] le one F := GammaEulerMesh.factorial_positive L
  have law : Γ ⊢[PRAAx] Lam wt i (pairT (scalarAt s.mesh x) F) ≐ A := by
    ipra_congr (Lam wt (var 0) (pairT (var 1) (var 2)) : PTm 3) with [.eqRefl i,mesh,.eqRefl F]
  have coeff : Γ ⊢[PRAAx] inst2 (arithmeticCoefficient s) i x ≐ C*A*Q := by
    rw [arithmetic_at]
    exact congrMul (congrMul (.eqRefl C) law) (.eqRefl Q)
  have clear : Γ ⊢[PRAAx] i*inst2 (arithmeticCoefficient s) i x ≐ (C*A)*fact K :=
    (congrMul (.eqRefl i) coeff).eqTrans
      ((show Γ ⊢[PRAAx] i*(C*A*Q) ≐ (C*A)*(i*Q) by ipra_ring).eqTrans
        (congrMul (.eqRefl _) (GammaEulerMesh.factorial_quotient i K hi hX)))
  have first : Γ ⊢[PRAAx] primeRow s i x ≐ radiusPoint (C*A) F :=
    (radius_congr clear (mul_comm (fact K) F)).eqTrans (radius_rescale _ _ (fact K) hF hK)
  have sample : Γ ⊢[PRAAx] radiusPoint A F ≐ logWeight l i :=
    (radius_embedding A F hF).eqSymm.eqTrans (mangoldt_at_factorial l i L hL)
  have prod : Γ ⊢[PRAAx] qmul (radiusPoint C one) (radiusPoint A F) ≐ radiusPoint (C*A) F :=
    (radius_multiply C one A F (le_refl _) hF).eqTrans (radius_congr (.eqRefl _) (one_mul _))
  exact first.eqTrans (prod.eqSymm.eqTrans (qmul_congr (natural_radius C) sample))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderMellinPrimeWeight
