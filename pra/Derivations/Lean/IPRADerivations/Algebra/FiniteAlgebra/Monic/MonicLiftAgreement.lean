import IPRADerivations.Algebra.FiniteAlgebra.Monic.DivisionReduction
import IPRADerivations.Algebra.PolynomialWords.MonicWordLift

/-! # Two encodings of the same monic coefficient word

Packing the low coefficients through a vector gives the same word
as repacking the digits directly. The target base need only be positive. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open HeckeColengthMonicWordLift (liftMonicWord subst_liftMonicWord lift_monic_word_lt
  lift_monic_word_digit_mod prescribedMonicWord)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem residue_relation_eq_lift (p q d W : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] residueRelation p q d W ≐ liftMonicWord p q d W := by
  refine word_ext hq (residue_relation_lt _ _ _ _ hq) (lift_monic_word_lt _ _ _ _ hq) ?_
  simp only [Syn.shift,subst_residueRelation,subst_liftMonicWord]
  have pos := Order.shift_one_le hq
  exact (residue_relation_at _ _ _ _ _ pos.wk .hyp0).eqTrans
    (lift_monic_word_digit_mod _ _ _ _ _ pos.wk .hyp0).eqSymm

theorem residue_relation_eq_prescribed (p k d : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] residueRelation p (pw p k) d (firstMonicIrreducibleWord p d) ≐
      prescribedMonicWord p k d :=
  residue_relation_eq_lift _ _ _ _ (pw_one_le hp k)

#print axioms residue_relation_eq_lift
#print axioms residue_relation_eq_prescribed

end LeanProofs.IPRA.Algebra.FiniteAlgebra
