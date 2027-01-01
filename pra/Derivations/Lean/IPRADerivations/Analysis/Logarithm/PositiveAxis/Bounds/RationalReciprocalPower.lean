import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmHarmonicFloor
import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Moduli.HarmonicDyadic

/-! # A signed logarithmic bound for a reciprocal power

The exponent uses truncated subtraction. The signed estimate remains
valid when the exponent vanishes because H exceeds D. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicDyadic (harmonicLogNumerator)
open Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N P E F M L : PTm n}

theorem under_reciprocal_monus (D H : PTm n)
    (ht : Γ ⊢[PRAAx] le one (E*F)) (h : Γ ⊢[PRAAx] under one N F (-ZT.ofNat P)) :
    Γ ⊢[PRAAx] under one (pw N (monus D H)) (E*F)
      (ZT.ofNat (E*(H*P)) - ZT.ofNat (E*D*P)) := by
  have scaled : Γ ⊢[PRAAx] under one N (E*F) (-ZT.ofNat (E*P)) :=
    change_scale (OrderTactics.one_le_of_mul_right ht) ht h (by ipra_lc)
  refine under_weaken ht (a := ZT.ofNat (monus D H) * -ZT.ofNat (E*P)) ?_ ?_
  · exact under_congr ht (pw_base_one _) (.eqRefl _) (.eqRefl _) (by ipra_lc)
      (power (monus D H) ht scaled)
  · ipra_zle 𝔞 (E*P)*sl (Common.le_add_monus D H)

theorem under_reciprocal_harmonic_monus (D H : PTm n)
    (ht : Γ ⊢[PRAAx] le one (E*fact L)) (hn : Γ ⊢[PRAAx] le one N)
    (hm : Γ ⊢[PRAAx] le one M) (hl : Γ ⊢[PRAAx] le (M*succ N) L) :
    let P := harmonicLogNumerator M N (fact L)
    Γ ⊢[PRAAx] under one (pw N (monus D H)) (E*fact L)
      (ZT.ofNat (E*(H*P)) - ZT.ofNat (E*D*P)) :=
  under_reciprocal_monus D H ht (under_reciprocal_harmonic hn hm hl)

#print axioms under_reciprocal_monus
#print axioms under_reciprocal_harmonic_monus

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
