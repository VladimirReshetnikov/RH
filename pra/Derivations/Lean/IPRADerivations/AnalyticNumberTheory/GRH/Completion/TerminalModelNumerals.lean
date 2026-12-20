import IPRADerivations.Foundations.StandardModel.NumeralGenerators

/-! Truth at a point, numeral generation and agreement with the standard model. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

namespace TerminalModelGuard

export LeanProofs.IPRA.Foundations.GeneratedModels (theory maximal)

end TerminalModelGuard

namespace TerminalModelNumerals

export LeanProofs.IPRA.Foundations.GeneratedModels
  (Generated numeral_surjective holds_at_numerals numeralTheory theory_of_generated)

end TerminalModelNumerals
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
