import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRadixFamily

/-! Choose one digit width by a finite sum over site extents and
radices. Multiplying by the ambient stride allows each site to keep
its own diagram radix. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def sizeBody : PTm 2 :=
  entry (fstT (var 1)) (var 0) + entry (sndT (var 1)) (var 0)

def radixBudget (X B Q : PTm n) := succ (ap2 (sumF sizeBody) Q (pairT X B))
ipra_subst radixBudget

def radixWidth (X B m N Q : PTm n) := radixBudget X B Q * directionStride m N
ipra_subst radixWidth [subst_radixBudget,subst_directionStride]

theorem radix_budget_at (X B Q s : PTm n) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] le (entry X s + entry B s) (radixBudget X B Q) := by
  have read : Γ ⊢[PRAAx] inst2 sizeBody s (pairT X B) ≐ entry X s + entry B s := by
    ipra_eval [sizeBody,subst_entry]
  exact le_trans (le_congr read (.eqRefl _) (sum_term_le sizeBody (x := pairT X B) hs)) (le_succ_self _)

theorem radix_budget_power (p X B Q : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] le (radixBudget X B Q) (pw p (radixBudget X B Q)) := by
  have h := pw_bernoulli_unit (Γ := Γ) one (ap2 (sumF sizeBody) Q (pairT X B))
  ipra_rw [pw_base_one,pw_base_one] at h
  refine le_trans ?_ (pw_le_pw _ hp.andE₁)
  unfold radixBudget
  ipra_le sl h + sl (zero_le (one : PTm n) (Γ := Γ))

theorem Family.fits_radix_width (f : Family n) (p X B m N Q s : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] lt s Q)
    (hx : Γ ⊢[PRAAx] entry X s ≐ f.extent) (hb : Γ ⊢[PRAAx] entry B s ≐ f.radix)
    (hm : Γ ⊢[PRAAx] le f.rank m) (hN : Γ ⊢[PRAAx] le (TerminalSourceFamilyTable.horizon f.shape) N) :
    Γ ⊢[PRAAx] f.fitsDigit p (radixWidth X B m N Q) := by
  have both := le_trans (le_congr (congrAdd hx hb) (.eqRefl _) (radix_budget_at X B Q s hs))
    (radix_budget_power p X B Q hp)
  have room : Γ ⊢[PRAAx] le f.stride (directionStride m N) := Order.succ_le_succ (pairT_mono hm hN)
  have pos : Γ ⊢[PRAAx] le one (directionStride m N) := Common.one_le_succ _
  have width := pw_pow (Γ := Γ) p (radixBudget X B Q) (directionStride m N)
  refine .andI (le_congr (.eqRefl _) width (le_trans (le_trans (le_add_right _ _) both)
    (le_base_pw pos))) ?_
  exact le_congr (.eqRefl _) width (le_trans (pw_le_pw_exp (Common.one_le_succ _) room)
    (pw_le_pw _ (le_trans (le_add_left _ _) both)))

#print axioms radix_budget_at
#print axioms radix_budget_power
#print axioms Family.fits_radix_width

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
