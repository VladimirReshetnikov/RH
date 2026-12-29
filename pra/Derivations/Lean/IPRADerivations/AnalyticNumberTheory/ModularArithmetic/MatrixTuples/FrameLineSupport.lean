import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameIncidenceTotal

/-! # Support of the deviation from the off-line incidence count

An exceptional count forces every coordinate outside the chosen
line to vanish. This direction avoids selecting an off-line coordinate.
The argument works by deciding the count equality in arithmetic. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p t i Z j : PTm n}

def onCoordinateLine (p t i Z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift t) ⟶ neg (var 0 ≐ Syn.shift i) ⟶
    entry (Syn.shift p) (Syn.shift t) (Syn.shift Z) (var 0) zero ≐ zero)

ipra_subst onCoordinateLine [Syn.subst_shift,Syn.shift_subst,subst_entry]

theorem onCoordinateLine_at (h : Γ ⊢[PRAAx] onCoordinateLine p t i Z)
    (hj : Γ ⊢[PRAAx] lt j t) (ne : Γ ⊢[PRAAx] neg (j ≐ i)) :
    Γ ⊢[PRAAx] entry p t Z j zero ≐ zero := by
  ipra_elim h at j with [hj,ne] using [onCoordinateLine,subst_entry]

theorem lineIncidence_cases (hp : Γ ⊢[PRAAx] prime p) (ht : Γ ⊢[PRAAx] le two t)
    (hi : Γ ⊢[PRAAx] lt i t) (hz : Γ ⊢[PRAAx] lt Z (pw p t)) :
    Γ ⊢[PRAAx] (lineIncidence p t i Z ≐ pw p (monus t two)) ⋎ onCoordinateLine p t i Z := by
  ipra_cases eq_or_ne (lineIncidence p t i Z) (pw p (monus t two)) as [h,h] with [hp,ht,hi,hz]
  · exact .orI₁ h
  refine .orI₂ ?_
  have b : _ ⊢[PRAAx] lt Z (size p t one) :=
    lt_congr (.eqRefl _) (Common.pw_one _).eqSymm hz
  unfold onCoordinateLine
  ipra_enter [hj,ne] with [hp,ht,hi,b,h] using [Fermat.subst_prime,subst_entry,subst_size,subst_lineIncidence]
  ipra_scope k sh Δ
  ipra_cases zero_or_succ (entry (sh p) (sh t) (sh Z) k zero) as [z,z] with [hp,ht,hi,hj,ne,b,h]
  · exact z
  exact .botE _ (h.impE (lineIncidence_off hp ht hi hj ne b (Common.one_le_of_pos z)))

theorem line_incidence_mass (hp : Γ ⊢[PRAAx] le two p) (ht : Γ ⊢[PRAAx] le two t)
    (hi : Γ ⊢[PRAAx] lt i t) :
    Γ ⊢[PRAAx] ap2 (sumF (oB incidencePair)) (pw p t) (incidenceData p t i) ≐
      pw p (monus t two) * pw p t := by
  have e : Γ ⊢[PRAAx] pred t + pred t ≐ monus t two + t := by
    have v := Common.pos_of_two_le ht
    ipra_lc natEq (eq_add_of_le ht) - natEq v - natEq v
  exact ipra_chain [line_incidence_total hp hi, ← pw_add _ _ _, congrAp2 powF e (.eqRefl p), pw_add _ _ _]

#print axioms onCoordinateLine_at
#print axioms lineIncidence_cases
#print axioms line_incidence_mass

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
