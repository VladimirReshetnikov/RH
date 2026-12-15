import IPRADerivations.Algebra.FiniteSeries.MonicParameterJet
import IPRADerivations.Algebra.FiniteSeries.WordResidual

/-! # Recover a word residual from equality of the first I residue coordinates -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients

open_ipra
open Coefficients


variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def wordResidual (Q p D I R S V d L A B : PTm n) :=
  wordProjection d L (residualJet Q p D I R S V (wordLength d L) A B (wordBlock d L * two))

theorem packet_word_residual [MonicCoefficients] [CoordinateCoefficients] (Q p D I R S U V d L A B : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket Q p D I R S U V)
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) Q D (wordLength d L) A)
    (low : Γ ⊢[PRAAx] jetVanish Q D (wordLength d L) A (wordBlock d L * two))
    (norm : Γ ⊢[PRAAx] jetAdd Q D (wordLength d L) (jetZero Q D (wordLength d L)) A ≐ A)
    (other : Γ ⊢[PRAAx] wordLow d L Q D B two)
    (same : Γ ⊢[PRAAx] projectJet p I (wordLength d L) A ≐
      projectJet p I (wordLength d L) (wordTable d L Q D B)) :
    let N := wordLength d L
    let J := wordTable d L Q D
    let E := wordResidual Q p D I R S V d L A (J B)
    Γ ⊢[PRAAx] wordLow d L Q D E two ⋏
      (A ≐ jetAdd Q D N (J B) (jetAct Q D R S N (generatorPower Q D R S I) (J E))) := by
  have eq := packet_residual _ _ _ _ _ _ _ _ _ _ _ _ packet same norm low
    (word_table_vanish _ _ _ _ _ _ other)
  exact .andI (word_projection_low _ _ _ _ _ _ eq.andE₁)
    (word_residual_equation _ _ _ _ _ _ _ _ _ _ supp (word_table_support _ _ _ _ _) eq.andE₂)

#print axioms packet_word_residual

end LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
