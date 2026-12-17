import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.DyadicFrequency
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPhaseFrequencies

/-! # Opposite signs on a dyadic sample grid

Use the full phase period as the sample count. A pair of unequal
frequencies determines the displacement and the common exponent.
Only the unphased matrices have to be transported. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Analysis.RationalNegacyclic

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.CyclicFrequency
  (separate subst_separate separate_spec)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open RationalCyclicShift (forward)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {B H M F E G X Y T i L D : PTm 2} {b h m x u j t : PTm n}

def baseAction (G X Y T p : PTm 2) (b m x u j : PTm n) :=
  let k := inst2 p j u
  let S := inst2 T j u
  let send := fun V : PTm 2 => matEq (matMul S (inst2 V j x) b b m) (inst2 V k x) b m
  matEq (metricGram (inst2 G k x) S b b) (inst2 G j x) b b ⋏ send X ⋏ send Y

ipra_subst baseAction [subst_inst2,subst_matMul,subst_matEq,
  RationalMatrixTraceAndProjectors.subst_metricGram]

theorem move_dyadic (size : Γ ⊢[PRAAx] inst2 L zero u ≐ h+h)
    (rows : Γ ⊢[PRAAx] inst2 B zero x ≐ b) (half : Γ ⊢[PRAAx] inst2 H zero x ≐ h)
    (cols : Γ ⊢[PRAAx] inst2 M zero x ≐ m) (hh : Γ ⊢[PRAAx] le one h)
    (cover : Γ ⊢[PRAAx] dvd (h+h) (pw two t))
    (diff : Γ ⊢[PRAAx] neg (rem (inst2 F zero x) (h+h) ≐ rem (inst2 E zero x) (h+h)))
    (step : Γ ⊢[PRAAx] inst2 D zero u ≐ separate h t (inst2 F zero x) (inst2 E zero x))
    (inc : Γ ⊢[PRAAx] inst2 i j u ≐ inst2 D zero u*inst2 E zero x)
    (base : Γ ⊢[PRAAx] baseAction G X Y T (forward L D) b m x u j) :
    Γ ⊢[PRAAx] phaseMove G (character X B H M F) (character Y B H M E) T i (forward L D) b h m x u j := by
  have hn := le_trans hh (le_add_right h h)
  have full (f : PTm n) : Γ ⊢[PRAAx] rem ((h+h)*f) (h+h) ≐ zero :=
    dvd_of_eq' (Common.pos_of_one_le hn) (w := f) (.eqRefl _)
  refine move_of_frequencies size rows half cols hn hh (full _) (full _) ?_ inc
    base.andE₁ base.andE₂.andE₁ base.andE₂.andE₂
  ipra_rw [step] using [rem]
  exact separate_spec hh cover diff

#print axioms move_dyadic

end LeanProofs.IPRA.Analysis.RationalNegacyclic
