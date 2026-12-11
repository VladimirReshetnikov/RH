import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterCardinality
import IPRADerivations.AnalyticNumberTheory.Sieve.Weights.SieveWeightFacts

/-! The literal retained catalogue with its appended principal entry has
length at most the original positive modulus. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaCatalogueSize

open_ipra
open GeneratedExponentTables (count)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem augmented_count_le (q : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (succ (count q)) q :=
  le_congr (RetainedCharacterCardinality.augmented_count_eq_totient q hq).eqSymm (.eqRefl _)
    (SieveWeightFacts.phi_le (Analysis.RationalIntegerNormalization.positive_form hq))

#print axioms augmented_count_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaCatalogueSize
