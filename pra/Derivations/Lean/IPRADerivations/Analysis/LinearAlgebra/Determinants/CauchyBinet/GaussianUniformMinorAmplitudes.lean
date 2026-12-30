import IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.GaussianMinorFamilyProfiles

/-! # Uniform amplitudes for a family of rotated minors

The degree and rotation weight depend only on the shared dimensions.
The hypotheses are the dimension inequalities for the selected blocks.
The two profiles and all higher coefficients are computed. -/

set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianMinorProjection

open_ipra

open LeanProofs.IPRA.PairedSum (sndB)
open GaussianRationalFiniteProduct (qprod product_index_congr)
open GaussianRationalReciprocal (power powerF)
open GaussianRationalTranslation (evaluate_congr)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianExponentialPolynomialSum (amplitude subst_amplitude)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {b N : PTm 2} {K : PTm 1} {x : PTm n}

def familyCoefficients (A B b N : PTm 2) (K : PTm 1) :=
  coefficients (fromLeft A) (sndB B) (shared b) (shared N) (count K)

theorem uniform_rotation (A B δ : PTm 2) (j i z : PTm n)
    (h : Γ ⊢[PRAAx] fits b N (inst1 K x) x) :
    let k := inst1 K x
    let m := ap2 (sumF (degree b N)) k x
    let w := ap2 (sumF (initialWeight δ N)) k x
    let C := familyCoefficients A B b N K
    let t := rotationBody (fromLeft A) (sndB B) (shared b) (shared N) (shared δ)
    Γ ⊢[PRAAx] qprod t k (pairT z (datum j i x)) ≐ qmul (power z w)
      (evaluate (amplitude (profile A N K) (profile B N K) C m j i x) z) := by
  intro k m w C t
  have eq := amplitude_rotation (shared δ) z (shared_fits j i h)
    (left_profile A N K j i x) (right_profile B N K j i x)
  have size : Γ ⊢[PRAAx] ap2 (sumF (degree (shared b) (shared N)))
      (inst1 (count K) (datum j i x)) (datum j i x) ≐ m := by
    rw [shared_degree]
    exact shared_sum _ _ _ _ _
  have wt : Γ ⊢[PRAAx] ap2 (sumF (initialWeight (shared δ) (shared N)))
      (inst1 (count K) (datum j i x)) (datum j i x) ≐ w := by
    rw [shared_weight]
    exact shared_sum _ _ _ _ _
  refine (product_index_congr t (count_at K j i x).eqSymm (.eqRefl _)).eqTrans
    (eq.eqTrans (qmul_congr (congrAp2 powerF wt (.eqRefl z)) (evaluate_congr ?_ (.eqRefl z))))
  ipra_congr_app (amplitude (profile A N K) (profile B N K) C)
    [size,.eqRefl j,.eqRefl i,.eqRefl x] using [C,familyCoefficients,subst_amplitude]

#print axioms uniform_rotation

end LeanProofs.IPRA.Analysis.GaussianMinorProjection
