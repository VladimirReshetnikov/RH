import IPRADerivations.Algebra.FiniteSeries.VanishingSums
import IPRADerivations.Algebra.FiniteSeries.PowerComposition

/-! The square of a solution Y = A¹ + Y^p agrees with A² below order 3a.
Keeping A¹ explicit accommodates input codes that are not reduced. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- In Y² = X² + (XE + EY), both remaining products start at order a+b. -/
theorem jet_square_leading (q F R S N X E Y a b i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (hX : Γ ⊢[PRAAx] jetVanish q F N X a) (hE : Γ ⊢[PRAAx] jetVanish q F N E b)
    (hY : Γ ⊢[PRAAx] jetVanish q F N Y a) (eqn : Γ ⊢[PRAAx] Y ≐ jetAdd q F N X E)
    (hi : Γ ⊢[PRAAx] lt i N) (cut : Γ ⊢[PRAAx] lt i (a+b)) :
    Γ ⊢[PRAAx] entry (jetMul q F R S N Y Y) i ≐ entry (jetMul q F R S N X X) i := by
  let mul := jetMul q F R S N
  have tail := jet_vanish_add q F N (mul X E) (mul E Y) (a+b)
    (jet_vanish_mul _ _ _ _ _ _ _ _ _ hX hE)
    (jet_vanish_weaken _ _ _ _ _ _ (jet_vanish_mul _ _ _ _ _ _ _ _ _ hE hY)
      (le_congr (.eqRefl _) (add_comm a b) (le_refl _)))
  have lead := (jet_mul_congr q F R S N (.eqRefl X) eqn).eqTrans
    (jet_mul_add _ _ _ _ _ _ _ _ hq)
  have expand := (jet_mul_congr q F R S N eqn (.eqRefl Y)).eqTrans
    ((jet_add_mul _ _ _ _ _ _ _ _ hq).eqTrans
      ((jet_add_congr _ _ _ lead (.eqRefl _)).eqTrans
        ((jet_add_assoc _ _ _ _ _ _ hq).eqTrans (jet_add_comm _ _ _ _ _))))
  refine (entry_congr expand (.eqRefl i)).eqTrans ((jet_add_at _ _ _ _ _ _ hi).eqTrans ?_)
  refine Prf.eqTrans ?_ (entry_congr (jet_zero_add_mul q F R S N X X hq) (.eqRefl i))
  exact (sum_congr _ _ ((jet_vanish_at _ _ _ _ _ _ tail hi cut).eqTrans
    (jet_zero_at _ _ _ _ hi).eqSymm) (.eqRefl _)).eqTrans (jet_add_at _ _ _ _ _ _ hi).eqSymm

theorem frobenius_leading (q F R S N A Y p a i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hp : Γ ⊢[PRAAx] le two p)
    (hA : Γ ⊢[PRAAx] jetVanish q F N A a) (hY : Γ ⊢[PRAAx] jetVanish q F N Y a)
    (eqn : Γ ⊢[PRAAx] Y ≐ jetAdd q F N (jetPower q F R S N A one) (jetPower q F R S N Y p))
    (hi : Γ ⊢[PRAAx] lt i N) (cut : Γ ⊢[PRAAx] lt i (a+a+a)) :
    Γ ⊢[PRAAx] entry (jetMul q F R S N Y Y) i ≐ entry (jetPower q F R S N A two) i := by
  have first := jet_vanish_power q F R S N A a one hA
  ipra_rw [Common.mul_one_right] at first using [subst_jetVanish]
  have last := jet_vanish_weaken q F N _ (a+a) _ (jet_vanish_power q F R S N Y a p hY)
    (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left a hp))
  refine (jet_square_leading _ _ _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq)
    first last hY eqn hi (lt_congr (.eqRefl _) (add_assoc _ _ _) cut)).eqTrans ?_
  exact entry_congr ((jet_power_add q F R S N A one one hq hF hR).eqSymm.eqTrans
    (jet_power_congr _ _ _ _ _ (.eqRefl _) (by ipra_ring))) (.eqRefl _)

#print axioms jet_square_leading
#print axioms frobenius_leading

end LeanProofs.IPRA.Algebra.FiniteSeries
