import IPRADerivations.Algebra.FiniteSeries.FullParameterJet
import IPRADerivations.Algebra.FiniteSeries.WordResidual

/-! # Recover a word table error through a parameter of independent degree

Use full coordinate agreement and common vanishing below an arbitrary
degree a. The word mask only constrains the two given series. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients


variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def fullWordResidual (q p F R S D I X V d L A B a : PTm n) :=
  wordProjection d L (fullResidualJet q p F R S D I X V (wordLength d L) A
    (wordTable d L q F B) (wordBlock d L * a))

theorem full_word_residual [CoordinateCoefficients] [MonicCoefficients]
    (q p F R S D I X U V d L A B a : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] dvd p q)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) (hi : Γ ⊢[PRAAx] le I D)
    (root : Γ ⊢[PRAAx] coeffPower q F R S X D ≐ coeffScale q F p U)
    (inv : Γ ⊢[PRAAx] coeffMul q F R S U V ≐ coeffUnit q F R S)
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) A)
    (low : Γ ⊢[PRAAx] jetVanish q F (wordLength d L) A (wordBlock d L * a))
    (norm : Γ ⊢[PRAAx] jetAdd q F (wordLength d L) (jetZero q F (wordLength d L)) A ≐ A)
    (other : Γ ⊢[PRAAx] wordLow d L q F B a)
    (same : Γ ⊢[PRAAx] projectJet p F (wordLength d L) A ≐
      projectJet p F (wordLength d L) (wordTable d L q F B)) :
    let N := wordLength d L
    let J := wordTable d L q F
    let E := fullWordResidual q p F R S D I X V d L A B a
    Γ ⊢[PRAAx] wordLow d L q F E a ⋏
      (A ≐ jetAdd q F N (J B) (jetAct q F R S N (coeffPower q F R S X I) (J E))) := by
  have eq := full_residual_jet q p F R S D I X U V _ _ _ _ hq hp hd hF hR hi root inv same
    norm low (word_table_vanish _ _ _ _ _ _ other)
  exact .andI (word_projection_low _ _ _ _ _ _ eq.andE₁)
    (word_residual_equation _ _ _ _ _ _ _ _ _ _ supp (word_table_support _ _ _ _ _) eq.andE₂)

#print axioms full_word_residual

end LeanProofs.IPRA.Algebra.FiniteSeries
