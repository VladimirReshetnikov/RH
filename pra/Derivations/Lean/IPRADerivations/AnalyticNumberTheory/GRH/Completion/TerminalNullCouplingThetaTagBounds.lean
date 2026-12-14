import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTest
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCutoffSupport

/-! Read the true length, digit and degree constraints inside the larger tag box. -/

set_option autoImplicit false
set_option maxHeartbeats 1320000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open Primes (prime)
open TerminalRowMultiplicity (digitRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Decode the whole storage box, including words outside the true list bounds. -/
theorem untag_span (r d U L E J z : PTm n)
    (hE : Γ ⊢[PRAAx] lt E (span r d)) (hJ : Γ ⊢[PRAAx] lt J (span d d))
    (hz : Γ ⊢[PRAAx] lt z (span d U)) :
    let i := tag r d U L E J z
    Γ ⊢[PRAAx] (blocks r d U i ≐ L) ⋏ (labels r d U i ≐ E) ⋏
      (powers r d U i ≐ J) ⋏ (letter d U i ≐ z) := by
  have pos (a b : PTm n) := Common.pos_of_one_le (span_positive (Γ := Γ) a b)
  have out := div_mod_unique_at (pos d U) (.eqRefl (tag r d U L E J z)) hz
  have mid := div_mod_unique_at (pos r d) out.andE₁ hE
  have inn := div_mod_unique_at (pos d d) mid.andE₁ hJ
  exact .andI inn.andE₁ (.andI mid.andE₂ (.andI inn.andE₂ out.andE₂))


/-- Retesting the four fields gives the same result as testing the raw words. -/
theorem valid_tag_iff (p r d U M L E J z : PTm n)
    (hE : Γ ⊢[PRAAx] lt E (span r d)) (hJ : Γ ⊢[PRAAx] lt J (span d d))
    (hz : Γ ⊢[PRAAx] lt z (span d U)) :
    let i := tag r d U L E J z
    Γ ⊢[PRAAx] Fm.iff (valid p r d U M (blocks r d U i) (labels r d U i)
      (powers r d U i) (letter d U i)) (valid p r d U M L E J z) := by
  intro i
  have inv := untag_span r d U L E J z hE hJ hz
  ipra_rw [inv.andE₁,inv.andE₂.andE₁,inv.andE₂.andE₂.andE₁,inv.andE₂.andE₂.andE₂]
    using [subst_valid]
  exact .andI (.impI .hyp0) (.impI .hyp0)

theorem valid_half (p r d U M L E J z : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (v : Γ ⊢[PRAAx] valid p r d U M L E J z) :
    Γ ⊢[PRAAx] le L (quo d two) := by
  have hd : Γ ⊢[PRAAx] le (couplingTotal p (chosenExponents M (digitRows r L E) L)
      (digitRows d L J) L) d := le_congr (.eqRefl _) v.andE₂.andE₂ (le_add_right _ _)
  exact le_trans (repeated_count_le _ _ _ hp) (coupling_half _ _ _ _ _ hp hd)

theorem valid_tag_bounds (p r d U M L E J z : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hE : Γ ⊢[PRAAx] lt E (span r d)) (hJ : Γ ⊢[PRAAx] lt J (span d d))
    (hz : Γ ⊢[PRAAx] lt z (span d U))
    (h : let i := tag r d U L E J z
         Γ ⊢[PRAAx] valid p r d U M (blocks r d U i) (labels r d U i)
           (powers r d U i) (letter d U i)) :
    Γ ⊢[PRAAx] le L (quo d two) ⋏ lt E (pw r L) ⋏ lt J (pw d L) ⋏
      (couplingTotal p (chosenExponents M (digitRows r L E) L) (digitRows d L J) L +
        prefDegree d U z ≐ d) := by
  have v := (valid_tag_iff p r d U M L E J z hE hJ hz).iffMp h
  exact .andI (valid_half _ _ _ _ _ _ _ _ _ hp v) v

theorem tag_valid (p r d U M L E J z : PTm n) (hL : Γ ⊢[PRAAx] le L (quo d two))
    (hE : Γ ⊢[PRAAx] lt E (pw r L)) (hJ : Γ ⊢[PRAAx] lt J (pw d L))
    (hz : Γ ⊢[PRAAx] lt z (span d U))
    (h : Γ ⊢[PRAAx] couplingTotal p (chosenExponents M (digitRows r L E) L) (digitRows d L J) L +
      prefDegree d U z ≐ d) :
    let i := tag r d U L E J z
    Γ ⊢[PRAAx] valid p r d U M (blocks r d U i) (labels r d U i)
      (powers r d U i) (letter d U i) := by
  have len := le_trans hL (Division.quo_le_self Common.two_pos)
  exact (valid_tag_iff p r d U M L E J z (fits_span _ _ _ _ len hE)
    (fits_span _ _ _ _ len hJ) hz).iffMpr (.andI hE (.andI hJ h))

#print axioms untag_span
#print axioms valid_tag_iff
#print axioms valid_half
#print axioms valid_tag_bounds
#print axioms tag_valid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
