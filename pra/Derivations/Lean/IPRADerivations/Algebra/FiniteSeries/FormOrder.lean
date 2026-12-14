import IPRADerivations.Algebra.FiniteSeries.LinearForm
import IPRADerivations.Algebra.FiniteSeries.MonomialOrder
import IPRADerivations.Algebra.FiniteSeries.VanishingSums
import IPRADerivations.Algebra.FiniteSeries.WordIndex

/-! # Lower bounds on the order of linear forms

A linear combination inherits any common lower bound on the orders of
its inputs. Packing a monomial of degree k puts it at or beyond block k,
even if the position lies outside the retained series. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem linear_form_vanish (q F R S N t A Z a : PTm n)
    (inputs : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      jetVanish (Syn.shift q) (Syn.shift F) (Syn.shift N)
        (entry (Syn.shift Z) (var 0)) (Syn.shift a))) :
    Γ ⊢[PRAAx] jetVanish q F N (linearForm q F R S N t A Z) a := by
  unfold linearForm
  refine jet_vanish_sum _ _ _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_formData]
  ipra_rw [form_at] using [subst_jetVanish]
  exact jet_vanish_act _ _ _ _ _ _ _ _ (inputs.allOpen.wk.impE hi)

theorem word_monomial_vanish (q F d L e k V : PTm n) :
    Γ ⊢[PRAAx] jetVanish q F (wordLength d L)
      (jetMonomial q F (wordLength d L) (wordIndex d L e k) V) (wordBlock d L * k) :=
  jet_vanish_weaken _ _ _ _ _ _ (jet_monomial_vanish _ _ _ _ _) (le_add_right _ _)

#print axioms linear_form_vanish
#print axioms word_monomial_vanish

end LeanProofs.IPRA.Algebra.FiniteSeries
