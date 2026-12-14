import IPRADerivations.Algebra.FiniteSeries.JetMapSums
import IPRADerivations.Algebra.FiniteSeries.WordLift

/-! # Map a packed sum of word tables by verifying each summand -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_map_words (f g u : PTm 2) (Q D R S p I r s x d L m y z : PTm n)
    (h : Γ ⊢[PRAAx] coeffHom f Q D R S p I r s x)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      jetMap f (wordLength (Syn.shift d) (Syn.shift L)) (Syn.shift x)
        (wordTable (Syn.shift d) (Syn.shift L) (Syn.shift Q) (Syn.shift D)
          (inst2 g (var 0) (Syn.shift y))) ≐ inst2 u (var 0) (Syn.shift z))) :
    Γ ⊢[PRAAx] jetMap f (wordLength d L) x (wordTable d L Q D (jetSum g Q D (wordBlock d L) m y)) ≐
      jetSum u p I (wordLength d L) m z := by
  refine (jet_map_congr f _ _ (word_table_sum g _ _ _ _ _ _)).eqTrans ?_
  refine jet_map_sum f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h ?_
  ipra_enter [hi] using [subst_wordLiftData]
  exact (jet_map_congr f _ _ (word_lift_at g _ _ _ _ _ _)).eqTrans (rows.allOpen.wk.impE hi)

#print axioms jet_map_words

end LeanProofs.IPRA.Algebra.FiniteSeries
