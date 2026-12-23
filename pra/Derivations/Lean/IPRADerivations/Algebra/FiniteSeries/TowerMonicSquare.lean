import IPRADerivations.Algebra.FiniteSeries.TowerMonicLift

/-! # Lifting a square root in a prescribed monic quotient

The two Newton iterates produce a root and its inverse at
precision p^k. Both use the repacked relation of the same word. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra (residueRelation)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis generatorRelation)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def liftedWordSquare (q d R S δ u b t k : PTm n) :=
  nthRootIter q d R S (coeffNeg q d (coeffScale q d δ (basis q d zero))) two
    (coeffScale q d one b) (coeffScale q d u (coeffScale q d one t)) k

def liftedWordSquareInv (q d R S δ u b t k : PTm n) :=
  coeffScale q d two (nthRootInvIter q d R S (coeffNeg q d (coeffScale q d δ (basis q d zero))) two
    (coeffScale q d one b) (coeffScale q d u (coeffScale q d one t)) k)

omit [Coefficients] in
ipra_subst liftedWordSquare [subst_nthRootIter,subst_coeffNeg,subst_coeffScale,subst_basis,two]
omit [Coefficients] in
ipra_subst liftedWordSquareInv [subst_nthRootInvIter,subst_coeffNeg,subst_coeffScale,subst_basis,two]

variable [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients]

theorem monic_lifted_square (p k d W S T δ u b t : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hd : Γ ⊢[PRAAx] le two d) (hW : Γ ⊢[PRAAx] lt W (pw p d))
    (hu : Γ ⊢[PRAAx] rem (two * u) p ≐ one)
    (sq : Γ ⊢[PRAAx] coeffMul p d W T b b ≐ coeffNeg p d (coeffScale p d δ (basis p d zero)))
    (inv : Γ ⊢[PRAAx] coeffMul p d W T b t ≐ coeffUnit p d W T) :
    let q := pw p k
    let R := residueRelation p q d W
    let B := liftedWordSquare q d R S δ u b t k
    let U := liftedWordSquareInv q d R S δ u b t k
    Γ ⊢[PRAAx] coeffScale q d one B ≐ B ⋏ coeffScale q d one U ≐ U ⋏
      coeffMul q d R S B B ≐ coeffNeg q d (coeffScale q d δ (basis q d zero)) ⋏
      coeffMul q d R S B U ≐ coeffUnit q d R S ⋏
      coeffScale p d one B ≐ coeffScale p d one b := by
  intro q R B U
  let N := succ d
  let A := monicWordSeq p d W N
  have size : Γ ⊢[PRAAx] lt d N := le_refl N
  have pos := le_trans Common.one_le_two hp
  have low : Γ ⊢[PRAAx] generatorRelation p d (residueVector p d A) ≐ W :=
    monic_word_seq_generator_relation p d W N pos size hW
  have high : Γ ⊢[PRAAx] generatorRelation q d (residueVector q d A) ≐ R :=
    monic_word_seq_residue_relation p q d W N pos (le_base_pw hk) size
  ipra_rw [← low] at sq using [subst_coeffMul]
  ipra_rw [← low] at inv using [subst_coeffMul,subst_coeffUnit]
  unfold B U
  ipra_rw [← high] using [subst_coeffScale,subst_liftedWordSquare,subst_liftedWordSquareInv,
    subst_coeffMul,subst_coeffUnit]
  exact tower_e_neg_scalar_sqrt p k N A d S T δ u b t hp hk hd (le_of_lt size) hu sq inv

#print axioms monic_lifted_square

end LeanProofs.IPRA.Algebra.FiniteSeries
