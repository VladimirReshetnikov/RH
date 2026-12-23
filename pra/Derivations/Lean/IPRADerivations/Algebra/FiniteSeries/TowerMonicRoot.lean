import IPRADerivations.Algebra.FiniteFields.Annihilators.Existence
import IPRADerivations.Algebra.FiniteSeries.TowerMonicLift

/-! # Lifting a separated root in the matrix coefficient ring

The Hensel iterate uses the word obtained by repacking the low
coefficients in base `p^k`. The root stays separated and projects
back to the prescribed residue vector. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra (residueRelation residue_relation_eq_prescribed)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (search_succeeds)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicWordLift
  (prescribedMonicWord prescribed_monic_word_one)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (generatorRelation)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- Start Newton iteration at the given residue coordinates. The supplied
`u` is an inverse of the order `H` modulo the residue characteristic. -/
def liftedWordRoot (q d R S H u Z k : PTm n) :=
  let w := coeffScale q d one Z
  nthRootIter q d R S (coeffUnit q d R S) H w (coeffScale q d u w) k

omit [Coefficients] in
ipra_subst liftedWordRoot [subst_nthRootIter,subst_coeffScale,subst_coeffUnit]

variable [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients]

theorem monic_lifted_root (p k d W S T H u Z : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hd : Γ ⊢[PRAAx] le two d) (hW : Γ ⊢[PRAAx] lt W (pw p d))
    (hH : Γ ⊢[PRAAx] le one H) (inv : Γ ⊢[PRAAx] rem (H * u) p ≐ one)
    (sep : Γ ⊢[PRAAx] separatedPowers p d W T Z H) :
    let q := pw p k
    let R := residueRelation p q d W
    let z := liftedWordRoot q d R S H u Z k
    Γ ⊢[PRAAx] coeffScale q d one z ≐ z ⋏ separatedPowers q d R S z H ⋏
      coeffScale p d one z ≐ coeffScale p d one Z := by
  intro q R z
  let N := succ d
  let A := monicWordSeq p d W N
  have size : Γ ⊢[PRAAx] lt d N := le_refl N
  have pos := le_trans Common.one_le_two hp
  have low : Γ ⊢[PRAAx] generatorRelation p d (residueVector p d A) ≐ W :=
    monic_word_seq_generator_relation p d W N pos size hW
  have high : Γ ⊢[PRAAx] generatorRelation q d (residueVector q d A) ≐ R :=
    monic_word_seq_residue_relation p q d W N pos (le_base_pw hk) size
  have start : Γ ⊢[PRAAx] separatedPowers p d
      (generatorRelation p d (residueVector p d A)) T Z H := by
    ipra_rw [low] using [subst_separatedPowers]
    exact sep
  have root := tower_e_root_of_unity p k N A d S T H u Z hp hk hd (le_of_lt size) hH inv start.andE₁
  have lift := tower_e_separated_powers p k N A d S T H u Z hp hk hd (le_of_lt size) hH inv start
  unfold z
  ipra_rw [high.eqSymm] using [subst_coeffScale,subst_liftedWordRoot,subst_separatedPowers]
  exact .andI root.andE₁ (.andI lift root.andE₂.andE₂.andE₂)

/-- Use the prescribed field word already at precision one. The search
bound follows from primality and the positive degree. -/
theorem prescribed_lifted_root (p k d S T H u Z : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hd : Γ ⊢[PRAAx] le two d)
    (hH : Γ ⊢[PRAAx] le one H) (inv : Γ ⊢[PRAAx] rem (H * u) p ≐ one)
    (sep : Γ ⊢[PRAAx] separatedPowers p d (prescribedMonicWord p one d) T Z H) :
    let q := pw p k
    let R := prescribedMonicWord p k d
    let z := liftedWordRoot q d R S H u Z k
    Γ ⊢[PRAAx] coeffScale q d one z ≐ z ⋏ separatedPowers q d R S z H ⋏
      coeffScale p d one z ≐ coeffScale p d one Z := by
  intro q R z
  have pos := le_trans Common.one_le_two hp.andE₁
  have fit := search_succeeds hp (le_trans Common.one_le_two hd)
  have link : Γ ⊢[PRAAx] residueRelation p q d (firstMonicIrreducibleWord p d) ≐ R :=
    residue_relation_eq_prescribed p k d pos
  ipra_rw [prescribed_monic_word_one p d pos fit] at sep using [subst_separatedPowers]
  unfold z
  ipra_rw [link.eqSymm] using [subst_coeffScale,subst_liftedWordRoot,subst_separatedPowers]
  exact monic_lifted_root p k d _ S T H u Z hp.andE₁ hk hd fit hH inv sep

#print axioms monic_lifted_root
#print axioms prescribed_lifted_root

end LeanProofs.IPRA.Algebra.FiniteSeries
