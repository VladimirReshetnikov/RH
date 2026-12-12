import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainSmoothing

/-! Compare the same smoothed positive part at the source factorial
and the factorial of its own cutoff. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainSmoothingScale

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open TerminalLocalPrimeGain (positivePart positive_part_read)
open TerminalGainSmoothing (kernel)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem kernel_as_part (p e C F : PTm n) :
    Γ ⊢[PRAAx] kernel (pw p e) C one F ≐ positivePart p e C one F := by
  unfold kernel positivePart
  exact congrMonus (mul_comm _ _) ((one_mul F).eqTrans (Common.mul_one_right F).eqSymm)

/-- The source and cutoff factorials represent the same finite
smoothing factor. The tail branch pays an exactly zero term. -/
theorem same_fraction (p e C N : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (cover : Γ ⊢[PRAAx] le C N) :
    let q := pw p e
    Γ ⊢[PRAAx] fact C*kernel q C one (fact N) ≐ fact N*kernel q C one (fact C) := by
  intro q
  have positive := Common.pos_of_one_le (pw_one_le hp e)
  have source := kernel_as_part (Γ := Γ) p e C (fact N)
  have cutoff := kernel_as_part (Γ := Γ) p e C (fact C)
  refine .orE (lt_or_le q C) ?_ ?_
  · ipra_branch below with [cover,hp,positive,source,cutoff]
    have sourceRead := positive_part_read p e C one N hp (le_trans (le_of_lt below) cover)
    have cutoffRead := positive_part_read p e C one C hp (le_of_lt below)
    apply Common.mul_cancel_eq positive
    have first := (congrMul (.eqRefl q) (congrMul (.eqRefl (fact C)) source)).eqTrans
      (by ipra_ring : _ ⊢[PRAAx] q*(fact C*positivePart p e C one (fact N)) ≐ fact C*(q*positivePart p e C one (fact N)))
    have other := (congrMul (.eqRefl q) (congrMul (.eqRefl (fact N)) cutoff)).eqTrans
      (by ipra_ring : _ ⊢[PRAAx] q*(fact N*positivePart p e C one (fact C)) ≐ fact N*(q*positivePart p e C one (fact C)))
    have reorder : (lt q C)::Γ ⊢[PRAAx] fact C*(fact N*monus C (q*one)) ≐
        fact N*(fact C*monus C (q*one)) := by ipra_ring
    exact first.eqTrans ((congrMul (.eqRefl (fact C)) sourceRead).eqTrans
      (reorder.eqTrans (other.eqTrans (congrMul (.eqRefl (fact N)) cutoffRead)).eqSymm))
  · ipra_branch beyond with [hp,source,cutoff]
    have bound : le C q::Γ ⊢[PRAAx] le C (C*one) := le_congr (.eqRefl _) (Common.mul_one_right C).eqSymm (le_refl C)
    have sourceZero := source.eqTrans (TerminalLocalPrimeGain.zero_at_cutoff p e C one (fact N) C hp beyond bound)
    have cutZero := cutoff.eqTrans (TerminalLocalPrimeGain.zero_at_cutoff p e C one (fact C) C hp beyond bound)
    exact (mul_eq_zero_of_right sourceZero).eqTrans (mul_eq_zero_of_right cutZero).eqSymm

#print axioms same_fraction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainSmoothingScale
