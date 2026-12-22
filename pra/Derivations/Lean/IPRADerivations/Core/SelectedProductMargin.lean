import IPRADerivations.Core.ProdLemmas

/-!
# Bounds for a selected factor of a product

Given `E f(j) ≤ C g(j)` at every index, multiply the bounds before
and after `i`. This leaves both selected terms visible and contributes
exactly `N - 1` copies of the bound. The comparison is valid even when
some factors vanish. For positive denominators we can cancel their
whole product. Taking all denominators to be one gives the integer case.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Multiply pointwise comparisons after scaling both sides by constants. -/
theorem prod_cross_cap (f g : PTm 2) (x N C E : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (Syn.shift E * inst2 f (var 0) (Syn.shift x))
        (Syn.shift C * inst2 g (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] le (pw E N * ap2 (prodF f) N x) (pw C N * ap2 (prodF g) N x) := by
  let P : Fm PTm (n + 1) :=
    le (pw (Syn.shift E) (var 0) * ap2 (prodF f) (var 0) (Syn.shift x))
      (pw (Syn.shift C) (var 0) * ap2 (prodF g) (var 0) (Syn.shift x))
  ipra_qfind_upto N with P (le_QF _ _) only [P, pw, subst_le, PTm.subst_mul, subst_ap2]
  · have base (F : PTm 2) (B : PTm n) :
        Γ ⊢[PRAAx] pw B zero * ap2 (prodF F) zero x ≐ one :=
      (congrMul (pw_zero B) (prod_zero F x)).eqTrans (one_mul one)
    exact le_congr (base f E).eqSymm (base g C).eqSymm (le_refl one)
  · let Δ := lt (var 0) (Syn.shift N) :: P :: Γ.map Fm.shift
    have step (F : PTm 2) (B : PTm (n + 1)) :
        Δ ⊢[PRAAx] pw B (succ (var 0)) * ap2 (prodF F) (succ (var 0)) (Syn.shift x) ≐
          (pw B (var 0) * ap2 (prodF F) (var 0) (Syn.shift x)) *
            (B * inst2 F (var 0) (Syn.shift x)) :=
      (congrMul (pw_succ B _) (prod_succ F _ _)).eqTrans (by dsimp only [inst2]; ipra_ring)
    exact le_congr (step f (Syn.shift E)).eqSymm (step g (Syn.shift C)).eqSymm
      (Common.mul_le_mul (Prf.hyp1 (φ := P)) h.atBoundedStep)

private theorem at_tail_index (N M K : PTm n) (P : Fm PTm (n + 1))
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ P))
    (split : Γ ⊢[PRAAx] N ≐ M + K) :
    (lt (var 0) (Syn.shift K) :: Γ.map Fm.shift) ⊢[PRAAx]
      P.subst (Syn.repl (Syn.shift M + var 0)) := by
  let j : PTm (n + 1) := var 0
  let Δ := lt j (Syn.shift K) :: Γ.map Fm.shift
  have e : Δ ⊢[PRAAx] Syn.shift N ≐ Syn.shift M + Syn.shift K := by
    simpa only [Syn.shift, PTm.subst_add] using (Order.shift_eq split).wk
  have hj : Δ ⊢[PRAAx] lt (Syn.shift M + j) (Syn.shift N) :=
    le_congr (add_succ _ _) e.eqSymm (add_le_add_left (Syn.shift M) Prf.hyp0)
  let index := Syn.shift M + j
  have fixes (A : Fm PTm n) : A.shift.subst (Syn.repl index) = A.shift := by
    simp only [Fm.shift, Fm.subst_subst]
    rfl
  have h := h.allOpen.subst (Syn.repl index)
  simp only [List.map_map, Function.comp_def, fixes, Fm.subst_imp, subst_lt, Syn.subst_var,
    Syn.repl_zero, subst_repl_shift] at h
  exact .impE h.wk hj

/-- Compare two products after singling out one factor from each. -/
theorem prod_le_selected_ratio (f g : PTm 2) (x N i C E : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N)
    (hcap : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (Syn.shift E * inst2 f (var 0) (Syn.shift x))
        (Syn.shift C * inst2 g (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] le (pw E (pred N) * ap2 (prodF f) N x * inst2 g i x)
      (pw C (pred N) * ap2 (prodF g) N x * inst2 f i x) := by
  let M := succ i
  let K := monus N M
  let y := pairT M x
  have split : Γ ⊢[PRAAx] N ≐ M + K := eq_add_of_le hi
  have hpre : Γ ⊢[PRAAx] le (pw E i * ap2 (prodF f) i x) (pw C i * ap2 (prodF g) i x) := by
    refine prod_cross_cap _ _ _ _ _ _ (.allImpI ?_)
    exact .impE hcap.allOpen.wk (lt_of_lt_of_le Prf.hyp0 (le_of_lt (Order.shift_lt hi).wk))
  have shiftedPair : Syn.shift y = pairT (Syn.shift M) (Syn.shift x) := by
    simp only [y, Syn.shift, subst_pairT]
  have htail := prod_cross_cap (offB f) (offB g) y K C E (.allImpI (by
    have h := at_tail_index N M K _ hcap split
    simp only [subst_le, PTm.subst_mul, subst_inst2, Syn.subst_var, Syn.repl_zero, subst_repl_shift] at h
    rw [shiftedPair]
    exact le_congr (congrMul (.eqRefl _) (inst2_offB_pair f _ _ _).eqSymm)
      (congrMul (.eqRefl _) (inst2_offB_pair g _ _ _).eqSymm) h))
  have exp : Γ ⊢[PRAAx] pred N ≐ i + K :=
    (congrPred (split.eqTrans (succ_add i K))).eqTrans (pred_succ _)
  have splitProduct (F : PTm 2) (B z : PTm n) : Γ ⊢[PRAAx]
      pw B (pred N) * ap2 (prodF F) N x * z ≐
        (pw B i * ap2 (prodF F) i x) * (pw B K * ap2 (prodF (offB F)) K y) * (inst2 F i x * z) := by
    have e := (congrAp2 powF (Γ := Γ) exp (.eqRefl B)).eqTrans (pw_add B i K)
    refine (congrMul (congrMul e (prod_factor_at F (x := x) hi)) (.eqRefl z)).eqTrans ?_
    dsimp only [K, M, y]
    ipra_ring
  exact le_congr (splitProduct f E _).eqSymm
    ((congrMul (.eqRefl _) (mul_comm _ _)).eqTrans (splitProduct g C _).eqSymm)
    (mul_le_mul_right _ (Common.mul_le_mul hpre htail))

/-- If the fractions (f(j)/g(j)) are bounded by (C/E), a cleared
product margin yields the selected factor's cleared margin, paying the
cap for precisely the other slots. Each factor retains its original
denominator in the product and the pointwise bounds. -/
theorem cleared_margin_of_ratio_prod (f g : PTm 2) (x N i C E L D : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N)
    (hcap : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (Syn.shift E * inst2 f (var 0) (Syn.shift x))
        (Syn.shift C * inst2 g (var 0) (Syn.shift x))))
    (hpos : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le one (inst2 g (var 0) (Syn.shift x))))
    (hprod : Γ ⊢[PRAAx] le (L * ap2 (prodF g) N x) (D * ap2 (prodF f) N x)) :
    Γ ⊢[PRAAx] le (L * pw E (pred N) * inst2 g i x) (D * pw C (pred N) * inst2 f i x) := by
  have cap := prod_le_selected_ratio f g x N i C E hi hcap
  refine Common.mul_cancel_le (prod_one_le_bounded g x N hpos) ?_
  have scaled := mul_le_mul_left (pw E (pred N) * inst2 g i x) hprod
  exact le_trans (le_congr (by ipra_ring) (.eqRefl _) scaled)
    (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left D cap))

/-- Isolate a live factor and bound the remaining `N - 1` factors by `B`. -/
theorem prod_le_selected_mul_pow_pred (f : PTm 2) (x N B i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N)
    (hbound : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (inst2 f (var 0) (Syn.shift x)) (Syn.shift B))) :
    Γ ⊢[PRAAx] le (ap2 (prodF f) N x) (inst2 f i x * pw B (pred N)) := by
  have unit {k : ℕ} (a b : PTm k) : inst2 one a b = one := by simp [inst2]
  have cap := prod_le_selected_ratio (Γ := Γ) f one x N i B one hi (.allImpI (by
    simp only [unit, show Syn.shift (one : PTm n) = one by simp [Syn.shift]]
    exact le_congr (one_mul _).eqSymm (Common.mul_one_right' _) hbound.allImpOpen))
  rw [unit] at cap
  refine le_congr ?_ ?_ cap
  · exact (Common.mul_one_right _).eqTrans
      ((congrMul (pw_base_one _) (.eqRefl _)).eqTrans (one_mul _))
  · exact (congrMul ((congrMul (.eqRefl _) (prod_one N x)).eqTrans (Common.mul_one_right _))
      (.eqRefl _)).eqTrans (mul_comm _ _)

/-- Transfer a cleared product lower bound to any live factor. The
second cleared inequality can account for the factor's scale or for a
comparison with a factor from a different level. -/
theorem cleared_margin_of_prod (f : PTm 2) (x N B i L D u v W : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N)
    (hbound : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (inst2 f (var 0) (Syn.shift x)) (Syn.shift B)))
    (hprod : Γ ⊢[PRAAx] le L (D * ap2 (prodF f) N x))
    (hfactor : Γ ⊢[PRAAx] le (u * inst2 f i x) (v * W)) :
    Γ ⊢[PRAAx] le (u * L) ((D * v * pw B (pred N)) * W) := by
  let E := pw B (pred N)
  have hP := prod_le_selected_mul_pow_pred f x N B i hi hbound
  have hL := mul_le_mul_left u (le_trans hprod (mul_le_mul_left D hP))
  exact le_trans hL (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (D * E) hfactor))

end LeanProofs.IPRA
