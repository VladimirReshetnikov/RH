import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.BinaryDampedReciprocal
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalDoublingBlock

/-! # Reciprocal bounds from positions in a finite list

If at most Cu objects have size at most u, their zero-based positions
in increasing size order satisfy i < Cu. The argument only needs this
last inequality. A zero row can use the full cutoff as its size. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.Analysis.BinaryDamping

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open GaussianEuclideanDistanceName (fraction fraction_order)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalFiniteSum (sum constant_fraction_bound)
open RationalNonnegativePowers (fraction_congr)

def ranked (M : PRAModel) (x : M.V) (H W : PTm 2) (C m V y : PTm 1) : Prop :=
  ∀ i, lt i (C*pw two (m*V)) ∈ theory M x →
    ∃ u, le one u ∈ theory M x ∧ lt i (C*u) ∈ theory M x ∧
      rationalLE (inst2 H i y) (fraction one u) ∈ theory M x ∧
      rationalLE (inst2 W i y) (damped m (pw two V) u) ∈ theory M x

variable {M : PRAModel} {x : M.V} {H W : PTm 2} {C m V y b t i : PTm 1}

theorem ranked.start (data : ranked M x H W C m V y) :
    rationalLE (sum H C y) (fraction C one) ∈ theory M x ∧
    rationalLE (sum W C y) (fraction C one) ∈ theory M x := by
  have first (j) (hj : lt j C ∈ theory M x) :
      rationalLE (inst2 H j y) (fraction one one) ∈ theory M x ∧
      rationalLE (inst2 W j y) (fraction one one) ∈ theory M x := by
    have fit : lt j (C*pw two (m*V)) ∈ theory M x := by
      ipra_derive [hj]
      exact lt_of_lt_of_le hj (le_congr (Common.mul_one_right _) (.eqRefl _)
        (mul_le_mul_left _ (pw_one_le Common.one_le_two _)))
    obtain ⟨u,hu,_,rh,rw⟩ := data j fit
    have e := ipra_fact [hu] => fraction_order one u one one hu (le_refl _) (by ipra_le sl hu)
    exact ⟨ipra_fact [rh,e] => transitive rh e, ipra_fact [rw,hu,e] =>
      transitive rw (transitive (damped_bounds m (pw two V) hu).andE₂ e)⟩
  have bound (f : PTm 2) (h : ∀ j, lt j C ∈ theory M x →
      rationalLE (inst2 f j y) (fraction one one) ∈ theory M x) :
      rationalLE (sum f C y) (fraction C one) ∈ theory M x := by
    have one' : le one one ∈ theory M x := by ipra_derive []; exact le_refl _
    ipra_derive [r := constant_fraction_bound one' h]
    exact rationalLE_congr (.eqRefl _) (fraction_congr (one_mul C) (.eqRefl _)) r
  exact ⟨bound H fun j hj => (first j hj).1,bound W fun j hj => (first j hj).2⟩

theorem ranked.slice (data : ranked M x H W C m V y) (hc : le one C ∈ theory M x)
    (hm : le one m ∈ theory M x) (hb : le (m*b) t ∈ theory M x)
    (ht : lt t (m*V) ∈ theory M x) (hi : lt i (C*pw two t) ∈ theory M x) :
    let j := C*pw two t+i
    rationalLE (inst2 H j y) (fraction one (one*pw two t)) ∈ theory M x ∧
    rationalLE (inst2 W j y) (fraction one (pw two b*pw two t)) ∈ theory M x := by
  intro j
  have fit : lt j (C*pw two (m*V)) ∈ theory M x := by
    ipra_derive [ht,hi]
    refine le_trans (b := C*pw two (succ t)) ?_
      (mul_le_mul_left C (pw_le_pw_exp Common.one_le_two ht))
    ipra_rw [pw_succ two t]
    ipra_le [j] sl hi
  obtain ⟨u,hu,hj,rh,rw⟩ := data j fit
  have low : le (pw two t) u ∈ theory M x := by
    ipra_derive [hc,hj]
    exact Common.mul_cancel_le hc (le_trans (le_add_right _ _) (le_of_lt hj))
  constructor
  · ipra_derive [rh,hu,low]
    exact transitive rh (fraction_order _ _ _ _ hu
      (Common.one_le_mul _ _ (le_refl _) (pw_one_le Common.one_le_two t)) (by ipra_le sl low))
  · ipra_derive [hm,hb,rw,hu,low]
    have h := damped_block hm (pw_one_le Common.one_le_two V) hu
      (le_trans (pw_le_pw_exp Common.one_le_two hb) low)
    refine transitive rw (transitive h (fraction_order _ _ _ _
      (Common.one_le_mul _ _ (pw_one_le Common.one_le_two b) hu)
      (Common.one_le_mul _ _ (pw_one_le Common.one_le_two b) (pw_one_le Common.one_le_two t)) ?_))
    ipra_le 𝔞 (pw two b) * sl low

#print axioms ranked.start
#print axioms ranked.slice

end LeanProofs.IPRA.Analysis.BinaryDamping
