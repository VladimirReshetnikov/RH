import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.AffineSumProgressions
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.SurfaceDilationScaling

/-! # Bridging 1D affine-sum progression sign bounds to surface coset discrepancies

Connects `AffineDifference.sum_progressions` (`0df9f0018`) with
`CloseExtrema.close` and `LatticeCount.surface` (`93e8643bf` / Wave 38):
- `close_of_absd_le` & `absd_le_of_close`: equivalence between `absd a b ≤ e`
  and `close e a b`.
- `sum_close_uniform`: sums `M` pointwise `e`-close pairs to get `close (M * e)`.
- `sum_progressions_close`: object-level `CloseExtrema.close d` version of
  `AffineDifference.sum_progressions` for signed sums of `R` products of `d`
  affine factors.
- `fiber_coset_surface_close`: if `M ≤ K * surface v d` transverse fibers each
  satisfy `close d`, their total satisfies `close ((K * d) * surface v d)`,
  matching the exact coset discrepancy format required by
  `LatticeCount.sublattice` and `LatticeCount.scaledSublattice`.

Zero `GRH/`, zero `Riemann/`, and zero `AnalyticNumberTheory/` imports. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.AffineDifference

open_ipra
open LeanProofs.IPRA.Foundations
open CloseExtrema (close close_mono)
open NaturalDistance (absd)

/-- Equivalence direction: `absd a b ≤ e` implies `close e a b`. -/
theorem close_of_absd_le {n : ℕ} {Γ : List (Fm PTm n)} {e a b : PTm n}
    (h : Γ ⊢[PRAAx] le (absd a b) e) : Γ ⊢[PRAAx] close e a b := by
  have hm1 : Γ ⊢[PRAAx] le (monus a b) e := le_trans (le_add_right (monus a b) (monus b a)) h
  have hm2 : Γ ⊢[PRAAx] le (monus b a) e := le_trans (le_add_left (monus b a) (monus a b)) h
  exact .andI
    (le_trans (Common.le_add_monus a b) (add_le_add_left b hm1))
    (le_trans (Common.le_add_monus b a) (add_le_add_left a hm2))

/-- Converse: `close e a b` implies `absd a b ≤ e`. -/
theorem absd_le_of_close {n : ℕ} {Γ : List (Fm PTm n)} {e a b : PTm n}
    (h : Γ ⊢[PRAAx] close e a b) : Γ ⊢[PRAAx] le (absd a b) e := by
  refine .orE (le_total a b) ?_ ?_
  · exact le_congr ((congrAdd Prf.hyp0 (.eqRefl _)).eqTrans (zero_add _)).eqSymm (.eqRefl _)
      (Order.monus_le_of_le_add h.wk.andE₂)
  · exact le_congr ((congrAdd (.eqRefl _) Prf.hyp0).eqTrans (add_zero _)).eqSymm (.eqRefl _)
      (Order.monus_le_of_le_add h.wk.andE₁)

private def sumAddConst (h : PTm 2) : PTm 2 :=
  addBody (Syn.subst ![var 0, fstT (var 1)] h) (sndT (var 1))

private theorem sum_le_sum_add_mul {n : ℕ} {Γ : List (Fm PTm n)} (f g : PTm 2) {M e y z : PTm n}
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      le (inst2 f (var 0) (Syn.shift y)) (inst2 g (var 0) (Syn.shift z) + Syn.shift e))) :
    Γ ⊢[PRAAx] le (ap2 (sumF f) M y) (ap2 (sumF g) M z + M * e) := by
  have h1 : Γ ⊢[PRAAx] le (ap2 (sumF f) M y) (ap2 (sumF (sumAddConst g)) M (pairT z e)) := by
    refine sum_le_params f (sumAddConst g) y (pairT z e) M (.allImpI ?_)
    have hr := rows.allImpOpen
    have hrhs : (lt (var 0) (Syn.shift M) :: Γ.map Fm.shift) ⊢[PRAAx]
        inst2 (sumAddConst g) (var 0) (Syn.shift (pairT z e)) ≐
          inst2 g (var 0) (Syn.shift z) + Syn.shift e := by
      unfold sumAddConst
      rw [inst2_addBody, shift_pairT]
      exact congrAdd
        (by
          rw [inst2, subst_reindex2]
          simp only [Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, subst_fstT]
          exact congrInst2 g (.eqRefl _) (fst_pair _ _))
        (by
          simp only [inst2, subst_sndT, Syn.subst_var, Matrix.cons_val_one]
          exact snd_pair _ _)
    exact le_congr (.eqRefl _) hrhs.eqSymm hr
  have hsum : Γ ⊢[PRAAx] ap2 (sumF (sumAddConst g)) M (pairT z e) ≐
      ap2 (sumF g) M z + M * e := by
    refine (sum_add (Syn.subst ![var 0, fstT (var 1)] g) (sndT (var 1)) M (pairT z e)).eqTrans ?_
    refine congrAdd ?_ ?_
    · refine sum_congr_bounded _ _ _ _ _ (.allImpI ?_)
      rw [inst2, subst_reindex2]
      simp only [Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, subst_fstT, shift_pairT]
      exact congrInst2 g (.eqRefl _) (fst_pair _ _)
    · refine (sum_congr_bounded (sndT (var 1)) (var 1 : PTm 2) (pairT z e) e M (.allImpI ?_)).eqTrans
        (sum_const_param M e)
      simp only [inst2, subst_sndT, Syn.subst_var, Matrix.cons_val_one, shift_pairT]
      exact snd_pair _ _
  exact le_congr (.eqRefl _) hsum h1

/-- Summing `M` pointwise `e`-close pairs gives `close (M * e)` between the sums. -/
theorem sum_close_uniform {n : ℕ} {Γ : List (Fm PTm n)} (f g : PTm 2) {M e y z : PTm n}
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      close (Syn.shift e) (inst2 f (var 0) (Syn.shift y)) (inst2 g (var 0) (Syn.shift z)))) :
    Γ ⊢[PRAAx] close (M * e) (ap2 (sumF f) M y) (ap2 (sumF g) M z) :=
  .andI
    (sum_le_sum_add_mul f g (.allImpI rows.allImpOpen.andE₁))
    (sum_le_sum_add_mul g f (.allImpI rows.allImpOpen.andE₂))

/-- `CloseExtrema.close` form of `AffineDifference.sum_progressions`:
for `r, s ≤ q`, the nonpositive counts of any signed sum of `R` products of `d`
affine factors on progressions `q*i + r` and `q*i + s` (`i < L`) are within `d`. -/
theorem sum_progressions_close (A B C : ZT 2) (d R q r s L : PTm 1)
    {Γ : List (Fm PTm 1)}
    (hr : Γ ⊢[PRAAx] le r q) (hs : Γ ⊢[PRAAx] le s q) :
    Γ ⊢[PRAAx] close d (sumCount A B C d R q r L) (sumCount A B C d R q s L) := by
  have h0 := (sum_progressions A B C d R q r s L).allOpen
  have h1 : Γ ⊢[PRAAx] le r q ⟶ le s q ⟶
      le (absd (sumCount A B C d R q r L) (sumCount A B C d R q s L)) d :=
    (h0.ofNil)
  exact close_of_absd_le (h1.impE hr |>.impE hs)

/-- Summing `M ≤ K * surface v d` transverse fibers that are each `d`-close gives
`close ((K * d) * surface v d)`, matching the coset discrepancy format required by
`LatticeCount.sublattice` and `LatticeCount.scaledSublattice`. -/
theorem fiber_coset_surface_close {Γ : List (Fm PTm 1)} (f g : PTm 2)
    {M K v d y z : PTm 1}
    (hM : Γ ⊢[PRAAx] le M (K * LatticeCount.surface v d))
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      close (Syn.shift d) (inst2 f (var 0) (Syn.shift y)) (inst2 g (var 0) (Syn.shift z)))) :
    Γ ⊢[PRAAx] close ((K * d) * LatticeCount.surface v d)
      (ap2 (sumF f) M y) (ap2 (sumF g) M z) :=
  close_mono (sum_close_uniform f g rows)
    (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_right d hM))

end LeanProofs.IPRA.Analysis.AffineDifference
