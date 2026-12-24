import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.Descent
import IPRADerivations.Core.MultiSums
import IPRADerivations.Core.SearchParameters
import IPRADerivations.Foundations.GeneratedModels.Membership

/-! # First preimage under a map with a stage parameter

Search the positions below E for one with image k at stage t.
The search returns E if there is no such position. Exact recovery
only requires uniqueness among preimages of this particular k. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.GeneratedModels.FirstPreimage

open_ipra
open ModelCompleteness (PRAModel)

private def test (F : PTm 3) : PTm 4 :=
  monus one (eqb (inst3 F (var 1) (var 0) (var 3)) (var 2))

def inverse (F : PTm 3) (E : PTm 1) : PTm 3 :=
  Search.Finite.mu (test F) (inst1 E (var 2)) ![var 0, var 1, var 2]

private theorem test_at (F : PTm 3) (t k l : PTm 1) :
    Search.Finite.applyBody (test F) l ![t, k, var 0] =
      monus one (eqb (inst3 F t l (var 0)) k) := by
  simp only [Search.Finite.applyBody, test, PTm.subst_monus, one, PTm.subst_succ,
    PTm.subst_zero, subst_eqb, subst_inst3, Syn.subst_var]
  rfl

private theorem inverse_at (F : PTm 3) (E t k : PTm 1) :
    inst3 (inverse F E) t k (var 0) = Search.Finite.mu (test F) E ![t, k, var 0] := by
  simp only [inverse, inst3, Search.Finite.subst_mu, subst_inst1, subst_vecCons,
    subst_vecEmpty, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, inst1_var]

variable {M : PRAModel} {x : M.V}

private theorem hit (F : PTm 3) {E t k : PTm 1}
    (h : lt (inst3 (inverse F E) t k (var 0)) E ∈ theory M x) :
    (inst3 F t (inst3 (inverse F E) t k (var 0)) (var 0) ≐ k) ∈ theory M x := by
  rw [inverse_at] at h ⊢
  ipra_derive [h]
  have e := (Search.Finite.search_spec (test F) E zero ![t, k, var 0]).andE₂.andE₁.impE h
  rw [test_at] at e
  exact Common.eq_of_eqb_compl_zero e

theorem inverse_lt_iff (F : PTm 3) (E t k : PTm 1) :
    lt (inst3 (inverse F E) t k (var 0)) E ∈ theory M x ↔
      ∃ l, lt l E ∈ theory M x ∧ (inst3 F t l (var 0) ≐ k) ∈ theory M x := by
  constructor
  · exact fun h => ⟨_, h, hit F h⟩
  · rintro ⟨l, hl, h⟩
    rw [inverse_at]
    ipra_derive [hl, h]
    have e := Common.eqb_compl_zero_of_eq h
    rw [← test_at] at e
    exact (Search.Finite.search_found e hl).andE₁

theorem inverse_exact (F : PTm 3) {E t k l : PTm 1} (hl : lt l E ∈ theory M x)
    (inj : ∀ a b, lt a E ∈ theory M x → lt b E ∈ theory M x →
      (inst3 F t a (var 0) ≐ k) ∈ theory M x → (inst3 F t b (var 0) ≐ k) ∈ theory M x →
      (a ≐ b) ∈ theory M x) :
    (inst3 F t l (var 0) ≐ k) ∈ theory M x ↔
      (inst3 (inverse F E) t k (var 0) ≐ l) ∈ theory M x := by
  constructor
  · intro h
    have hi := (inverse_lt_iff F E t k).mpr ⟨l, hl, h⟩
    exact inj _ l hi hl (hit F hi) h
  · intro e
    have hi := ipra_fact [hl, e] => lt_congr e.eqSymm (.eqRefl _) hl
    ipra_derive [e, h := hit F hi]
    exact (congrInst3 F (.eqRefl _) e.eqSymm (.eqRefl _)).eqTrans h

#print axioms inverse_lt_iff
#print axioms inverse_exact

end LeanProofs.IPRA.Foundations.GeneratedModels.FirstPreimage
