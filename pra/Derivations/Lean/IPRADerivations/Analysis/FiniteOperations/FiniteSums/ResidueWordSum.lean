import IPRADerivations.Foundations.WordZipSum

/-! # Reindex a natural sum by quotient and remainder words -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.ResidueGrid

open_ipra
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (signed_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem word_sum {L q : PTm n} (F : PTm 2) (d y : PTm n)
    (hL : Γ ⊢[PRAAx] le one L) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] ap2 (sumF F) (pw (L*q) d) y ≐
      ap2 (sumF (WordZip.mapped F)) (pw L d * pw q d) (pairT (WordZip.params L q d) y) := by
  have e : Γ ⊢[PRAAx] ZT.eq
      ((ZB.mk (WordZip.mapped F) zero).sum (pw L d * pw q d) (pairT (WordZip.params L q d) y))
      ((ZB.mk F zero).sum (pw L d * pw q d) y) := by
    refine signed_sum (WordZip.embedding d hL hq) ?_
    ipra_enter [_hi] using [WordZip.subst_params]
    refine congrAdd (WordZip.mapped_at F _ _ _) ?_
    simp only [ZB.val,inst2,ConciseIPRA.PTm.subst_zero]
    exact .eqRefl _
  let N := pw L d * pw q d
  let z := pairT (WordZip.params L q d) y
  change Γ ⊢[PRAAx] ap2 (sumF (WordZip.mapped F)) N z + ap2 (sumF zero) N y ≐
    ap2 (sumF F) N y + ap2 (sumF zero) N z at e
  refine (congrAp2 (sumF F) (pw_mul_bases L q d) (.eqRefl y)).eqTrans ?_
  exact (add_eq_of_right_zero (sum_zeroB N z)).eqSymm.eqTrans
    (e.eqSymm.eqTrans (add_eq_of_right_zero (sum_zeroB N y)))

#print axioms word_sum

end LeanProofs.IPRA.Analysis.ResidueGrid
