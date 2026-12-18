import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.PairMinimum
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalPermutationParts
import IPRADerivations.Analysis.Polynomials.RootFinding.RealRoots.PolynomialBisection

/-! # Pairing nonzero factors along a permutation

For a bounded permutation σ choose j minimizing the valuation of
f(j) g(σ(j)). The upper bound depends only on the two products, so
it works for a different permutation at every prime. -/

set_option autoImplicit false
set_option maxHeartbeats 710000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalProductValues

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalPermutationSum (range_at)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (rationalEq_of_eq)
open RationalPermutationSum (permutes subst_permutes sum_signed)
open RationalPrimeValuation (nonzero subst_nonzero value subst_value congr_value value_power value_multiply)
open RationalScalarDeterminantGaussianEmbedding (product)
open RationalScalarPowerGaussianEmbedding (power)
open private pull pull_at from IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalReindexValues

variable {n : ℕ} {Γ : List (Fm PTm n)} {f g P Q : PTm 2} {p N x y z L : PTm n}

def chosen (f g P : PTm 2) (p N x y z : PTm n) :=
  pairMinimum f (pull P g) p N x (pairT z y)

ipra_subst chosen [subst_pairMinimum,subst_pairT]

private theorem regular_pull (perm : Γ ⊢[PRAAx] permutes P Q N z)
    (h : Γ ⊢[PRAAx] regular g N y) :
    Γ ⊢[PRAAx] regular (pull P g) N (pairT z y) := by
  unfold regular
  ipra_enter [hi] with [perm,h] using [subst_permutes,subst_regular,subst_nonzero,subst_pairT,subst_inst2]
  ipra_rw [pull_at] using [subst_nonzero]
  exact regular_at h (range_at _ _ _ _ perm.andE₁ hi)

private theorem total_pull (p y : PTm n) (g : PTm 2) (perm : Γ ⊢[PRAAx] permutes P Q N z) :
    Γ ⊢[PRAAx] ZT.eq (total g p N y) (total (pull P g) p N (pairT z y)) := by
  apply sum_signed perm
  ipra_enter [_hi] using [ZB.subst_val,subst_pairT,subst_inst2]
  apply ZT.derive
  rw [ZT.toZ_eq (values_at g _ _ _),ZT.toZ_eq (values_at (pull P g) _ _ _)]
  apply ZT.toZ_eq
  ipra_rw [pull_at] using [subst_value]
  exact ZT.derive rfl

variable (hp : Γ ⊢[PRAAx] prime p) (hn : Γ ⊢[PRAAx] le one N)
  (hf : Γ ⊢[PRAAx] regular f N x) (hg : Γ ⊢[PRAAx] regular g N y)
  (perm : Γ ⊢[PRAAx] permutes P Q N z)

include hp hn hf hg perm

theorem permuted_pair :
    let j := chosen f g P p N x y z
    let a := multiply (inst2 f j x) (inst2 g (inst2 P j z) y)
    Γ ⊢[PRAAx] lt j N ⋏ nonzero a ⋏
      zle (ZT.ofNat N * value p a) (value p (product f N x) + value p (product g N y)) := by
  intro j a
  have m := pair_average hp hn hf (regular_pull perm hg)
  have v := congr_value p a _ hp m.andE₂.andE₁
    (rationalEq_of_eq (multiply_congr (.eqRefl _) (pull_at P g j z y).eqSymm))
  have b := total_pull p y g perm
  have u := value_product hp hf
  have w := value_product hp hg
  refine .andI m.andE₁ (.andI v.andE₁ ?_)
  ipra_zle zsl m.andE₂.andE₂ with ZT.toZ_eq b + ZT.toZ_eq u.andE₂ + ZT.toZ_eq w.andE₂ -
    𝔞 N * ZT.toZ_eq v.andE₂

theorem pair_of_root
    (eq : Γ ⊢[PRAAx] rationalEq (power L N) (multiply (product f N x) (product g N y)))
    (nz : Γ ⊢[PRAAx] nonzero L) :
    let j := chosen f g P p N x y z
    let a := multiply (inst2 f j x) (inst2 g (inst2 P j z) y)
    Γ ⊢[PRAAx] lt j N ⋏ nonzero a ⋏ zle (value p a) (value p L) := by
  have m := permuted_pair hp hn hf hg perm
  have t := value_multiply p _ _ hp (value_product hp hf).andE₁ (value_product hp hg).andE₁
  have u := congr_value p _ _ hp t.andE₁ eq
  have v := value_power p L N hp nz
  refine .andI m.andE₁ (.andI m.andE₂.andE₁ (PolynomialBisection.zle_scale_cancel hn ?_))
  ipra_zle zsl m.andE₂.andE₂ with ZT.toZ_eq t.andE₂ + ZT.toZ_eq u.andE₂ - ZT.toZ_eq v.andE₂

#print axioms permuted_pair
#print axioms pair_of_root

end LeanProofs.IPRA.Analysis.RationalProductValues
