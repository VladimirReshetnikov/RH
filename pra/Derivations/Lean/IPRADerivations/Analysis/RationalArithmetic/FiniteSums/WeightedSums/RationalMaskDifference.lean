import IPRADerivations.Analysis.RationalArithmetic.RationalDivision
import IPRADerivations.Foundations.GeneratedModels.Membership

/-! # Subtracting nested selections of a rational weight

The tests may be external predicates at a model point. The difference
of the two lists is still an explicit program. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMask

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open RationalArgmin (rationalEq rationalLE eq_le transitive)
open RationalArithmetic (add)
open RationalDivision (subtract subst_subtract subtract_rationalEq_congr subtract_self
  subtract_zero_right add_subtract_cancel_left rationalEq_of_eq rationalEq_recode
  rationalEq_symm rationalEq_trans)
open RationalGaussianEmbedding (scalarZero)

def pick (M : PRAModel) (x : M.V) (P : Prop) (a w : PTm 1) : Prop :=
  (P → rationalEq a w ∈ theory M x) ∧ (¬ P → rationalEq a scalarZero ∈ theory M x)

variable {M : PRAModel} {x : M.V} {P Q : Prop} {a b w : PTm 1}

theorem pick.interval (h : pick M x P a w) (hw : rationalLE scalarZero w ∈ theory M x) :
    (rationalLE scalarZero a ⋏ rationalLE a w) ∈ theory M x := by
  by_cases hp : P
  · ipra_derive [hw, e := h.1 hp]
    exact .andI (transitive hw (eq_le e.eqSymm)) (eq_le e)
  · ipra_derive [hw, e := h.2 hp]
    exact .andI (eq_le e.eqSymm) (transitive (eq_le e) hw)

theorem pick.diff (ha : pick M x P a w) (hb : pick M x Q b w) (sub : Q → P) :
    pick M x (P ∧ ¬ Q) (subtract a b) w := by
  constructor
  · rintro ⟨hp, hq⟩
    ipra_derive [ea := ha.1 hp, eb := hb.2 hq]
    exact rationalEq_trans (rationalEq_of_eq
      ((subtract_rationalEq_congr ea eb).eqTrans (subtract_zero_right w))) (rationalEq_recode w)
  · intro off
    obtain ⟨v, ea, eb⟩ : ∃ v, rationalEq a v ∈ theory M x ∧ rationalEq b v ∈ theory M x := by
      by_cases hq : Q
      · exact ⟨w, ha.1 (sub hq), hb.1 hq⟩
      · exact ⟨scalarZero, ha.2 (fun hp => off ⟨hp, hq⟩), hb.2 hq⟩
    ipra_derive [ea, eb]
    exact rationalEq_of_eq ((subtract_rationalEq_congr ea eb).eqTrans (subtract_self v))

theorem split {n : ℕ} {Γ : List (Fm PTm n)} (a b : PTm n) :
    Γ ⊢[PRAAx] rationalEq a (add b (subtract a b)) :=
  rationalEq_symm (rationalEq_trans (rationalEq_of_eq (add_subtract_cancel_left b a))
    (rationalEq_recode a))

def removed (F G : PTm 2) : PTm 2 := subtract F G

theorem removed_at {n : ℕ} (F G : PTm 2) (i y : PTm n) :
    inst2 (removed F G) i y = subtract (inst2 F i y) (inst2 G i y) := by
  simp only [inst2, removed, subst_subtract]

#print axioms pick.interval
#print axioms pick.diff
#print axioms split
#print axioms removed_at

end LeanProofs.IPRA.Analysis.RationalMask
