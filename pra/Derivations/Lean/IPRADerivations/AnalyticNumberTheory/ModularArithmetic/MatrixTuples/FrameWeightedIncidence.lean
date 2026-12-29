import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameLineSupport
import IPRADerivations.Combinatorics.WeightedTests.WeightedIncidence

/-! # Weighted line incidence over a prime field

For a function vanishing at zero with constant value a on the nonzero
multiples of eᵢ, weight each vector Z by the number of forms taking
value one at both eᵢ and Z. This gives p^(t−2) times the sum of the
function plus one extra copy of a inside the parentheses. -/

set_option autoImplicit false
set_option maxHeartbeats 810000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Combinatorics.WeightedTests.WeightedIncidence (away weighted_incidence)
open LeanProofs.IPRA.Foundations

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2} {p t i Z x a : PTm n}

def lineValue (F : PTm 2) (p t i x a : PTm n) :=
  Fm.all (lt (var 0) (pw (Syn.shift p) (Syn.shift t)) ⟶ neg (var 0 ≐ zero) ⟶
    onCoordinateLine (Syn.shift p) (Syn.shift t) (Syn.shift i) (var 0) ⟶
    inst2 F (var 0) (Syn.shift x) ≐ Syn.shift a)

ipra_subst lineValue [Syn.subst_shift,Syn.shift_subst,subst_inst2,subst_onCoordinateLine]

theorem lineValue_at (h : Γ ⊢[PRAAx] lineValue F p t i x a)
    (hz : Γ ⊢[PRAAx] lt Z (pw p t)) (nz : Γ ⊢[PRAAx] neg (Z ≐ zero))
    (onLine : Γ ⊢[PRAAx] onCoordinateLine p t i Z) :
    Γ ⊢[PRAAx] inst2 F Z x ≐ a := by
  ipra_elim h at Z with [hz,nz,onLine] using [lineValue,subst_onCoordinateLine,subst_inst2]

theorem line_incidence_away (hp : Γ ⊢[PRAAx] prime p) (ht : Γ ⊢[PRAAx] le two t)
    (hi : Γ ⊢[PRAAx] lt i t) (h : Γ ⊢[PRAAx] lineValue F p t i x a) :
    Γ ⊢[PRAAx] away (oB incidencePair) F (pw p t) (incidenceData p t i) x (pw p (monus t two)) a := by
  unfold away
  ipra_enter [hz,nz] with [hp,ht,hi,h] using [subst_inst2,subst_incidenceData,subst_lineValue,Fermat.subst_prime]
  ipra_cases lineIncidence_cases hp ht hi hz as [off,onLine] with [hp,h,hz,nz]
  · exact .orI₁ ((incidence_at _ hp.andE₁ hz).eqTrans off)
  · exact .orI₂ (lineValue_at h hz nz onLine)

theorem weighted_line_incidence (hp : Γ ⊢[PRAAx] prime p) (ht : Γ ⊢[PRAAx] le two t)
    (hi : Γ ⊢[PRAAx] lt i t) (h0 : Γ ⊢[PRAAx] inst2 F zero x ≐ zero)
    (h : Γ ⊢[PRAAx] lineValue F p t i x a) :
    Γ ⊢[PRAAx] NaturalGram.dot (oB incidencePair) F (pw p t) (incidenceData p t i) x ≐
      pw p (monus t two) * (a + ap2 (sumF F) (pw p t) x) := by
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) t
  have w0 := (incidence_at i hp.andE₁ pos).eqTrans (lineIncidence_zero t i hp.andE₁)
  exact weighted_incidence pos (line_incidence_mass hp.andE₁ ht hi) w0 h0 (line_incidence_away hp ht hi h)

#print axioms lineValue_at
#print axioms line_incidence_away
#print axioms weighted_line_incidence

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
