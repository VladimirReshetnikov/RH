import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearDual
import IPRADerivations.Foundations.KroneckerPredecessor
import IPRADerivations.Combinatorics.Multinomial.Predecessors

/-! # Predecessors of the degree words used by the dual lift -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

namespace LiftDual

open_ipra
open ReplayLinear (multiplicity subst_multiplicity)

export LeanProofs.IPRA.Foundations.KroneckerEncoding
  (digitAt subst_digitAt active subst_active lower subst_lower digit_bound active_of_pos
   active_of_zero lower_add placeValue place_value_at place_delta point_exponent
   digit_of_add positive_of_add subtractBody subtractAt subst_subtractAt subtract_at
   subtract_digit merge_subtract_at subtract_degree subtract_exponent lower_word
   digit_lower_same digit_lower_other)

variable {n : ℕ}

def previous (d N a i : PTm n) := active d N a i * multiplicity d N (lower d a i)
ipra_subst previous [subst_active,subst_multiplicity,subst_lower]

end LiftDual

namespace LiftSubst

export LeanProofs.IPRA.Foundations.KroneckerEncoding (lower_encoded place_le_index subtract_range lower_digit)
export LeanProofs.IPRA.Combinatorics.Multinomial
  (lower_decrease mode subst_mode modeBody modes subst_modes mode_at modes_zero modes_succ
   mode_zero mode_of_positive mode_ratio modes_prefix modes_total)

end LiftSubst

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
