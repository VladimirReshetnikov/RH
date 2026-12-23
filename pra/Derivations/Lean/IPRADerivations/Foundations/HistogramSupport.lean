import IPRADerivations.Foundations.NaturalHistogram
import IPRADerivations.Core.Pigeonhole
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.SumTactics

/-! # Cardinality of the image of a bounded list without repetitions

The histogram counts and the pigeonhole counts have different parameter
encodings. Reading both pointwise lets us sum the indicator of membership
by weighting each histogram entry by one. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.Foundations.NaturalHistogram

open_ipra
open LeanProofs.IPRA.Pigeonhole (noRep subst_noRep cnt count_le_one)
open FamilyComposition (map_family_at)
open NaturalGram (dot terms_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem count_eq_cnt (g : PTm 2) (k y i : PTm n) :
    Γ ⊢[PRAAx] count g k y i ≐ cnt g k i y := by
  refine (count_sum _ _ _ _).eqTrans ?_
  unfold cnt
  ipra_sum_lin on k [_hi]
  rw [Permutation.inst3_mB]
  exact indicator_at _ _ _ _

theorem indicator_count {g : PTm 2} {k y : PTm n} (i : PTm n)
    (distinct : Γ ⊢[PRAAx] noRep g k y) :
    Γ ⊢[PRAAx] monus one (eqb (cnt g k i y) zero) ≐ count g k y i := by
  let t := cnt g k i y
  have e : Γ ⊢[PRAAx] eqb t zero ≐ monus one t :=
    congrMonus (.eqRefl _) ((congrAdd (monus_zero t) (zero_monus t)).eqTrans (add_zero _))
  have cap : Γ ⊢[PRAAx] le t one := count_le_one (v := i) distinct
  exact (congrMonus (.eqRefl _) e).eqTrans
    ((Common.monus_monus_of_le cap).eqTrans (count_eq_cnt g k y i).eqSymm)

theorem support_sum (g f : PTm 2) (N k y x : PTm n)
    (fit : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      lt (inst2 g (var 0) (Syn.shift y)) (Syn.shift N)))
    (distinct : Γ ⊢[PRAAx] noRep g k y)
    (read : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ monus one (eqb (cnt g (Syn.shift k) (var 0) (Syn.shift y)) zero))) :
    Γ ⊢[PRAAx] ap2 (sumF f) N x ≐ k := by
  refine Prf.eqTrans ?_ ((weighted_count one g N k zero y fit).eqTrans ?_)
  · unfold dot
    apply sum_congr_bounded
    ipra_enter [hi] with [distinct] using [subst_noRep]
    ipra_rw [terms_at]
    rw [SumTactics.inst2_one]
    ipra_rw [one_mul]
    exact (read.allOpen.wk.impE hi).eqTrans (indicator_count _ distinct)
  · refine (SumTactics.sum_const_of _ _ one _ ?_).eqTrans (Common.mul_one_right _)
    ipra_enter [_hj]
    ipra_scope j sh Δ shifting [y]
    have e := map_family_at (Γ := Δ) one g j zero y'
    rw [SumTactics.inst2_one] at e
    exact e

#print axioms count_eq_cnt
#print axioms indicator_count
#print axioms support_sum

end LeanProofs.IPRA.Foundations.NaturalHistogram
