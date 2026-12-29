import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSylvester
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTriangularProduct

/-! # Sylvester equations from commuting block matrices

If a polynomial vanishes on W and takes value H on T, evaluating it on
the triangular matrix with diagonal W,T supplies the second matrix
below. Its upper right block solves the equation even when H is a
nonunit scalar modulo a composite modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N m t W X T U Z H : PTm n}

theorem triangular_commute_upper (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] N ≐ m+t)
    (comm : Γ ⊢[PRAAx] mul p N N N (triangular p N m t W X T) (triangular p N m t U Z H) ≐
      mul p N N N (triangular p N m t U Z H) (triangular p N m t W X T)) :
    Γ ⊢[PRAAx] add p m t (mul p m m t W Z) (mul p m t t X H) ≐
      add p m t (mul p m m t U X) (mul p m t t Z T) := by
  have h := le_trans Common.one_le_two hp
  have e := (triangular_product W X T U Z H hp hn).eqSymm.eqTrans
    (comm.eqTrans (triangular_product U Z H W X T hp hn))
  have f := horizontal_components hp (vertical_lt _ _ _ h hn) (vertical_lt _ _ _ h hn)
    (vertical_lt _ _ _ h hn) (vertical_lt _ _ _ h hn) e
  exact (vertical_components h (add_lt _ _ _ _ h) (mul_lt _ _ _ _ _ h)
    (add_lt _ _ _ _ h) (mul_lt _ _ _ _ _ h) f.andE₂).andE₁

theorem triangular_sylvester_equation (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] N ≐ m+t)
    (comm : Γ ⊢[PRAAx] mul p N N N (triangular p N m t W X T) (triangular p N m t zero Z H) ≐
      mul p N N N (triangular p N m t zero Z H) (triangular p N m t W X T)) :
    Γ ⊢[PRAAx] add p m t (mul p m m t W Z) (mul p m t t X H) ≐ mul p m t t Z T := by
  have h := le_trans Common.one_le_two hp
  refine (triangular_commute_upper hp hn comm).eqTrans ?_
  exact (add_eq _ _ _ (zero_mul_matrix _ _ _ _ h) (.eqRefl _)).eqTrans
    ((add_comm _ _ _ _ h).eqTrans (add_zero h (mul_lt _ _ _ _ _ h)))

theorem triangular_sylvester (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] N ≐ m+t)
    (comm : Γ ⊢[PRAAx] mul p N N N (triangular p N m t W X T) (triangular p N m t zero Z H) ≐
      mul p N N N (triangular p N m t zero Z H) (triangular p N m t W X T)) :
    Γ ⊢[PRAAx] sylvester p m t W T Z ≐ mul p m t t X H := by
  have h := le_trans Common.one_le_two hp
  exact sylvester_of_equation h (mul_lt _ _ _ _ _ h) (triangular_sylvester_equation hp hn comm)

#print axioms triangular_commute_upper
#print axioms triangular_sylvester_equation
#print axioms triangular_sylvester

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
