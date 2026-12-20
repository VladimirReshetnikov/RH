import IPRADerivations.Analysis.Series.Harmonic.RationalHarmonicInterval
import IPRADerivations.Analysis.Euler.HarmonicLogarithms.Algebra.HarmonicLogSample
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianCommonDenominatorSum
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianNaturalFraction

/-! A common factorial denominator for the actual harmonic logarithm observations and their finite sums. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.Analysis.HarmonicCommonScale

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (S_mono)
open LeanProofs.IPRA.AnalyticNumberTheory.MeshChange (S_denom)
open Products (fact)
open HarmonicLogSample (logSample)
open GammaEulerConstantName (mesh)
open GammaEulerMesh (factorial_positive)
open GammaMeshRobinLogBridge (harmonicLog harmonicNumerator)
open RationalArithmetic (represents)
open RationalCubeMidpoint (fraction fraction_represents)
open RationalIntegerNormalization (normalize_preserves_value)
open RationalNormalForm (normalize_well_formed)
open RationalGaussianEmbedding (embed embed_congr)
open GaussianDominantPairAlgebra (radiusPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" x:max => Groth.ι (IPRA.Q.mk Γ x)

/-- The original harmonic logarithm numerator at a common factorial
denominator ((QJ)!). -/
def commonLogNumerator (Q J N : PTm n) : PTm n :=
  monus (S (Q*N) (fact (Q*J))) (S Q (fact (Q*J)))

ipra_subst commonLogNumerator [S,fact]

/-- The mesh and the factorial horizon may be chosen independently. -/
theorem log_at_factorial (N Q L : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hL : Γ ⊢[PRAAx] le (Q*N) L) :
    let F := fact L
    Γ ⊢[PRAAx] embed (harmonicLog N Q) ≐ radiusPoint (monus (S (Q*N) F) (S Q F)) F := by
  intro F
  let F₀ := fact (Q*N)
  let A := monus (S (Q*N) F) (S Q F)
  have hQN : Γ ⊢[PRAAx] le Q (Q*N) :=
    le_congr (Common.mul_one_right Q) (.eqRefl _) (mul_le_mul_left Q hN)
  have f := factorial_positive (Γ := Γ) L
  have f₀ := factorial_positive (Γ := Γ) (Q*N)
  have eq1 := natEq (S_denom (le_refl (Q*N)) hL)
  have eq2 := natEq (S_denom hQN hL)
  have sums : Γ ⊢[PRAAx] S (Q*N) F ≐ S Q F+A := eq_add_of_le (S_mono F hQN)
  have original : Γ ⊢[PRAAx] represents (harmonicLog N Q) (harmonicNumerator N Q) F₀ :=
    normalize_preserves_value _ _ f₀
  have rationalEq : Γ ⊢[PRAAx] harmonicLog N Q ≐ fraction A F := by
    apply RationalFiniteSum.canonical_equal _ _ _ _ _ _
      (normalize_well_formed _ _ f₀) (normalize_well_formed _ _ f)
      original (fraction_represents A F f) f₀ f
    apply ZT.derive
    simp only [ZT.toZ_mul,ZT.toZ_ofNat]
    simp only [harmonicNumerator,ZT.toZ]
    ipra_simps
    have sub := natEq sums
    simp only [F,IPRA.Q.mk_add,map_add] at sub
    linear_combination -eq1+eq2+𝔞 (fact (Q*N))*sub
  exact (embed_congr rationalEq).eqTrans (GaussianNaturalFraction.radius_embedding A F f)

/-- An ordered harmonic block has the same real-axis encoding, even
when its lower endpoint differs from the mesh width. -/
theorem interval_at_factorial (a b Q L : PTm n) (hba : Γ ⊢[PRAAx] le b a) :
    let F := fact L
    Γ ⊢[PRAAx] embed (RationalHarmonicInterval.common a b Q L) ≐
      radiusPoint (monus (S (Q*a) F) (S (Q*b) F)) F := by
  intro F
  let C := monus (S (Q*a) F) (S (Q*b) F)
  have hF := factorial_positive (Γ := Γ) L
  have split := eq_add_of_le (S_mono F (mul_le_mul_left Q hba))
  have signed : Γ ⊢[PRAAx] ZT.eq (RationalHarmonicInterval.numerator a b Q L) (ZT.ofNat C) :=
    (add_zero _).eqTrans (split.eqTrans (add_comm _ _))
  have rep := GaussianRationalHorner.scalar_congr (.eqRefl _) signed (.eqRefl _)
    (RationalHarmonicInterval.common_value a b Q L)
  exact GaussianRationalHorner.canonical_unique _ _ _ F (RationalGaussianEmbedding.embed_canonical _)
    (GaussianRationalHorner.ofGaussian_canonical _ _ hF) hF
    (RationalGaussianEmbedding.embed_from_representation _ _ _ rep)
    (GaussianDominantPairAlgebra.radius_represents C F hF)

/-- Re-encode the original sampled logarithm at the common factorial
denominator without changing the Gaussian value. -/
theorem log_at_common_scale (l N J : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hJ : Γ ⊢[PRAAx] le N J) :
    let Q := mesh l
    Γ ⊢[PRAAx] logSample l N ≐ radiusPoint (commonLogNumerator Q J N) (fact (Q*J)) :=
  log_at_factorial N (mesh l) _ hN (mul_le_mul_left (mesh l) hJ)

export GaussianCommonDenominatorSum.Unscaled (radiusBody radius_body_at sum_at_common_scale)

end LeanProofs.IPRA.Analysis.HarmonicCommonScale
