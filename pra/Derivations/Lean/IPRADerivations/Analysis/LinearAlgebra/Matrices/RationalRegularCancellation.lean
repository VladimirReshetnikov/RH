import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCosetCancellation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectionCharacter
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularCharacter

/-! # Cancellation of two-sided translates of central packet coefficients

A single subgroup sum suffices for a central idempotent of the regular
group algebra. In particular this applies to the coefficients obtained
by convolving two complementary projection tests. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 16500

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (args total permutation total_pos)
open RationalArgmin (rationalEq)
open RationalFiniteSum (sum)
open RationalGaussianEmbedding (scalarZero)
open RationalIndependentColumns (idempotent)
open RationalSignedPairing (moved)

variable {n : ℕ} {Γ : List (Fm PTm n)} {t l r : PTm 2}
  {q p d f M z w a b : PTm n}

theorem Regular.central_coset_cancellation {c : PTm 2} {v : PTm n}
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one M)
    (hc : Γ ⊢[PRAAx] central c (total q p d f) (args q p d f) v)
    (idem : Γ ⊢[PRAAx] idempotent (centralKernel c (total q p d f) (args q p d f) v)
      (one*total q p d f))
    (hom : Γ ⊢[PRAAx] finiteHom t (permutation false) l r M (total q p d f) z (args q p d f) w)
    (vanish : Γ ⊢[PRAAx] rationalEq (sum (moved t c) M (pairT z v)) scalarZero)
    (ha : Γ ⊢[PRAAx] lt a (total q p d f)) (hb : Γ ⊢[PRAAx] lt b (total q p d f)) :
    Γ ⊢[PRAAx] rationalEq (sum (moved (cosetIndex t (permutation false)) c) M
      (pairT (cosetData a b z (args q p d f)) v)) scalarZero := by
  have laws := central_laws c d f v hq hp
  have pos := le_congr (.eqRefl _) (one_mul _).eqSymm (total_pos d f hq hp)
  exact coset_cancellation pos hm laws.andE₂ laws.andE₁ idem
    (diagonal_law hq hp (central_coefficients hq hp hc)) hom vanish ha hb

namespace ProjectionData

variable {D J : ProjectionData n} {U : PTm 2} {G H E F X m s B y : PTm n}

theorem pair_cancellation
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one M)
    (h : Γ ⊢[PRAAx] D.regularTest (total q p d f) (args q p d f))
    (k : Γ ⊢[PRAAx] J.regularTest (total q p d f) (args q p d f))
    (first : Γ ⊢[PRAAx] D.estimates U G H E X m s B (total q p d f) y)
    (second : Γ ⊢[PRAAx] J.estimates U G H F X m s B (total q p d f) y)
    (hom : Γ ⊢[PRAAx] finiteHom t (permutation false) l r M (total q p d f) z (args q p d f) w)
    (vanish : Γ ⊢[PRAAx] rationalEq (sum (moved t (D.pairCoeff J)) M
      (pairT z (D.pairArg J (total q p d f) (args q p d f)))) scalarZero)
    (ha : Γ ⊢[PRAAx] lt a (total q p d f)) (hb : Γ ⊢[PRAAx] lt b (total q p d f)) :
    let v := D.pairArg J (total q p d f) (args q p d f)
    Γ ⊢[PRAAx] rationalEq (sum (moved (cosetIndex t (permutation false)) (D.pairCoeff J)) M
      (pairT (cosetData a b z (args q p d f)) v)) scalarZero :=
  Regular.central_coset_cancellation hq hp hm
    (Regular.central_convolution hq hp (keep_central hq hp h) (keep_central hq hp k))
    (pair_idempotent hq hp h k first second) hom vanish ha hb

#print axioms Regular.central_coset_cancellation
#print axioms pair_cancellation

end ProjectionData

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
