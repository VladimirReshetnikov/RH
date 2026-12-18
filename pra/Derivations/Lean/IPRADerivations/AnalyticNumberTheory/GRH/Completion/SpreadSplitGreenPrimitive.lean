import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitFieldSingle
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitGreenFieldUnits

/-! # The primitive single-place mass

Every marked word defines a field. Its denominator is the number
of nonzero field elements, independent of the word. Hence the sum
of squares is the exact primitive count times one squared degree. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open Bessel (rootData subst_rootData)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (sel sel_spec)
open Labels (accept goodCount subst_goodCount)
open Labels.Primitive
open SpreadDualVolume (dimension)
open SpreadSingular (survivors subst_survivors)
open WordField (evaluation)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p r k M i t : PTm n}

namespace Labels.Primitive

ipra_subst selectedCount [subst_count,WordField.subst_size,WordField.subst_args,WordField.subst_maximal,
  HeckeColengthIrreducibleSearch.subst_firstMonicIrreducibleWord]

end Labels.Primitive

namespace Green

def primitiveDegree (p N : PTm n) :=
  rounded (survivors p N one) (staircase p N * WordField.size p N)

ipra_subst primitiveDegree [subst_rounded,subst_survivors,subst_staircase,WordField.subst_size]

theorem primitive_denominator (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hd : Γ ⊢[PRAAx] le two (succ r)) (hm : Γ ⊢[PRAAx] le one M)
    (hi : Γ ⊢[PRAAx] lt i (selectedCount p (succ r))) :
    let N := succ r
    let T := rootTest evaluation
    let a := Labels.Tuples.params (pw p N) (Labels.data p r M) (rootData p N)
    Γ ⊢[PRAAx] denominator p N one a (tuple T one a i) ≐ WordField.size p N := by
  intro N T a
  let w := sel T i (pw p N) (rootData p N)
  have selWord : Γ ⊢[PRAAx] Labels.Primitive.selected p N w := by
    have s := sel_spec T (P := pw p N) (p := rootData p N) hi
    exact .andI s.andE₁ s.andE₂.andE₁
  have fld := (primitive_at hp (le_trans Common.one_le_two hd) selWord).andE₁
  have remWord := (Division.div_mod_of_lt
    (Foundations.MixedRadix.pos_of_lt selWord.andE₁) selWord.andE₁).andE₂
  refine (SumTactics.prod_singleton factors _).eqTrans ((factor_at p N a _ zero).eqTrans ?_)
  ipra_rw [single_word hp hd hm hi,remWord] using [subst_units,rem,subst_ap2]
  exact field_units fld

theorem primitive_table (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hd : Γ ⊢[PRAAx] le two (succ r)) (hm : Γ ⊢[PRAAx] le one M)
    (hi : Γ ⊢[PRAAx] lt i (selectedCount p (succ r))) :
    let N := succ r
    let T := rootTest evaluation
    let a := Labels.Tuples.params (pw p N) (Labels.data p r M) (rootData p N)
    Γ ⊢[PRAAx] inst2 (table T) i (args p N one a) ≐ primitiveDegree p N := by
  intro N T a
  refine (table_at T p N one a i).eqTrans ?_
  unfold degree primitiveDegree
  ipra_rw [pw_one,primitive_denominator hp hd hm hi] using [subst_rounded]

theorem primitive_total (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hd : Γ ⊢[PRAAx] le two (succ r)) (hm : Γ ⊢[PRAAx] le one M) :
    let N := succ r
    let T := rootTest evaluation
    let z := rootData p N
    let a := Labels.Tuples.params (pw p N) (Labels.data p r M) z
    let t := primitiveDegree p N
    Γ ⊢[PRAAx] total (table T) (goodCount T p r M one z) (args p N one a) ≐
      selectedCount p N * (t*t) := by
  dsimp only
  ipra_rw [single_count hp hd hm] using [subst_total]
  apply SumTactics.sum_const_of
  ipra_enter [hi] with [hp,hd,hm] using [Fermat.subst_prime,subst_args,Labels.Tuples.subst_params,
    Labels.subst_data,subst_rootData,subst_selectedCount,subst_primitiveDegree,subst_inst2]
  have e := primitive_table hp hd hm hi
  simpa only [inst2,PTm.subst_mul] using congrMul e e

end Green

namespace Bessel

open Green (primitiveDegree subst_primitiveDegree)

theorem marked_mass (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hd : Γ ⊢[PRAAx] le two (dimension r k)) (hm : Γ ⊢[PRAAx] le one M) :
    let N := dimension r k
    let t := primitiveDegree p N
    Γ ⊢[PRAAx] goodMass p r k one M ≐ selectedCount p N * (t*t) := by
  have dims : Γ ⊢[PRAAx] dimension r k ≐ succ (two*r+k) := by unfold dimension; ipra_ring
  dsimp only [goodMass]
  ipra_rw [dims] using [Green.subst_total,subst_goodCount,subst_rootData,Green.subst_args,
    Labels.Tuples.subst_params,subst_primitiveDegree,subst_selectedCount]
  exact Green.primitive_total hp (le_congr (.eqRefl _) dims hd) hm

theorem marked_mass_of_order (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hd : Γ ⊢[PRAAx] le two (dimension r k)) (hm : Γ ⊢[PRAAx] le one M) :
    let N := dimension r k
    (Γ ⊢[PRAAx] survivors p N one ≐ Green.staircase p N * WordField.size p N * t) →
    (Γ ⊢[PRAAx] goodMass p r k one M ≐ quo (Totient.phi (WordField.size p N)) N * (t*t)) := by
  intro N order
  have h := WordField.first_valid hp (le_trans Common.one_le_two hd)
  have positive := Common.one_le_mul _ _ (Green.square p N (WordField.pos h)).andE₁ (WordField.size_pos h)
  have eq : Γ ⊢[PRAAx] primitiveDegree p N ≐ t := Green.rounded_exact _ _ _ positive order
  exact (marked_mass hp hd hm).eqTrans (congrMul (census_at hp (le_trans Common.one_le_two hd)).andE₂
    (congrMul eq eq))

#print axioms marked_mass
#print axioms marked_mass_of_order

end Bessel
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
