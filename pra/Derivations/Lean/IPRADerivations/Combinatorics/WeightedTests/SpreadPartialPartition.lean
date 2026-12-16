import IPRADerivations.Combinatorics.WeightedTests.SpreadWeightedFibers

/-! # A partial partition of a finite weighted sum

Each input whose label lies outside the chosen range contributes
zero. The remaining inputs contribute their weights exactly once. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem row_outside (tag W : PTm 2) (J i z x : PTm n) (h : Γ ⊢[PRAAx] le J (inst2 tag i z)) :
    Γ ⊢[PRAAx] inst2 (oB (incidence tag W)) i (pairT J (pairT z x)) ≐ zero := by
  refine (oB_at _ _ _ _).eqTrans ?_
  refine Prf.eqTrans ?_ (sum_delta_zero (var 1 : PTm 2) (x := inst2 W i x) h)
  apply sum_congr_bounded
  ipra_enter [_hj]
  rw [inst2_rowB,incidence_at,inst2_dB,
    show ∀ a b : PTm (n+1), inst2 (var 1 : PTm 2) a b = b by simp [inst2]]
  ipra_pair_simp using [subst_inst2,subst_eqb]

theorem row_le (tag W : PTm 2) (J i z x : PTm n) :
    Γ ⊢[PRAAx] le (inst2 (oB (incidence tag W)) i (pairT J (pairT z x))) (inst2 W i x) := by
  ipra_rcases lt_or_le (inst2 tag i z) J as inside | outside
  · exact le_congr (row_at tag W J i z x inside).eqSymm (.eqRefl _) (le_refl _)
  · exact le_congr (row_outside tag W J i z x outside).eqSymm (.eqRefl _) (zero_le _)

theorem partial_partition (tag W : PTm 2) (N J z x : PTm n) :
    Γ ⊢[PRAAx] le (ap2 (sumF (body tag W)) J (pairT N (pairT z x))) (ap2 (sumF W) N x) := by
  refine le_congr (fubini (incidence tag W) N J (pairT z x)) (.eqRefl _) ?_
  ipra_sum_lin on N [_hi]
  exact row_le _ _ _ _ _ _

#print axioms partial_partition

/-- A member contributes its full weight to its assigned label. -/
theorem cell_of_member (W : PTm 2) (x : PTm n) {tag : PTm 2} {i j z : PTm n}
    (e : Γ ⊢[PRAAx] inst2 tag i z ≐ j) :
    Γ ⊢[PRAAx] inst2 (cell tag W) i (pairT j (pairT z x)) ≐ inst2 W i x :=
  (cell_at _ _ _ _ _ _).eqTrans
    ((congrMul (eqb_of_eq e) (.eqRefl _)).eqTrans (one_mul _))

theorem member_le (W : PTm 2) (x : PTm n) {tag : PTm 2} {i N j z : PTm n}
    (hi : Γ ⊢[PRAAx] lt i N) (e : Γ ⊢[PRAAx] inst2 tag i z ≐ j) :
    Γ ⊢[PRAAx] le (inst2 W i x) (mass tag W N j z x) :=
  le_congr (cell_of_member W x e) (.eqRefl _) (term_le_sum _ hi)

theorem member_pair_le (W : PTm 2) (y : PTm n) {i N a j l k : PTm n} {out link : PTm 2}
    (hi : Γ ⊢[PRAAx] lt i N) (ho : Γ ⊢[PRAAx] inst2 out i a ≐ j)
    (hl : Γ ⊢[PRAAx] inst2 link i l ≐ k) :
    Γ ⊢[PRAAx] le (inst2 W i y) (mass link (cell out W) N k l (pairT j (pairT a y))) :=
  le_congr (cell_of_member W y ho) (.eqRefl _) (member_le _ _ hi hl)

#print axioms member_le
#print axioms member_pair_le

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
