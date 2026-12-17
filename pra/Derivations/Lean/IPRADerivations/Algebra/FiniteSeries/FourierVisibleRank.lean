import IPRADerivations.Algebra.FiniteSeries.FourierRankObstruction
import IPRADerivations.Algebra.FiniteSeries.CharFrobenius
import IPRADerivations.Algebra.FiniteSeries.GeometricCoefficients
import IPRADerivations.Algebra.FiniteSeries.HenselNewtonLift
import IPRADerivations.Algebra.FiniteSeries.MonicUnitAction
import IPRADerivations.Algebra.FiniteSeries.TowerPrescribedPoly
import IPRADerivations.Algebra.FiniteSeries.TowerAdicUniqueness
import IPRADerivations.Algebra.PolynomialWords.DivUnique
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.RSA
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Fermat
import IPRADerivations.Core.Search
import IPRADerivations.Core.SumSplit
import IPRADerivations.DiophantineNumberTheory.ModularCertificate

/-! # First-Visible-Coefficient Single-Row Rank Obstruction

Formalizes Theorem `fr:thm:obstruct` (`sections/rh_field.tex`) and the general
cyclotomic single-row rank-1 impossibility over `𝔽_p`:

1. **Section 1 (`CyclicVanishingMinorObstruction`)**: for prime `p`, prime `H`,
   `p ∤ H`, `H ∤ (p - 1)`, any `H`-periodic sequence `S[0..H-1]` with
   `p ∣ ∑_{i<H} S[i]` and some `r₀ < H` with `p ∤ S[r₀]` cannot satisfy all
   shifted 2×2 minor congruences `S[x₁+y₁] S[x₂+y₂] ≡ S[x₁+y₂] S[x₂+y₁] (mod p)`
   for `1 ≤ x₁, x₂, y₁, y₂ < H` (`cyclic_minor_sum_collapse`,
   `cyclic_rank_one_contradiction`).
2. **Section 2 (`SingleRowLinearFunctionalObstruction`)**: applies Section 1 to
   any single cyclotomic Fourier row `C · w^(j (p u + v))` over a monic packet
   `(p, G, r, T)` under any `ℤ/p`-linear functional `f` having a visible nonzero
   entry modulo `p` (`single_row_functional_minors_nonzero`,
   `single_row_functional_not_rank_one`).
3. **Section 3 (`FirstVisibleCoordinateObstruction`)**: computes the leading
   nonzero coordinate `s + (p + 1) t` of `a · L_u^p · L_v` in `R₀ = 𝔽_p[X]/(X^I)`
   (`r0_generator_nilpotent`, `r0_split_order`, `r0_mul_power_coord_zero`,
   `r0_single_form_leading_coord`), proving `first_visible_coefficient_obstruction`,
   `first_visible_prefix_obstruction`, and unconditional `p = 3, H = 5` witnesses
   `four_site_functional_obstruction_p3_H5` and
   `four_site_first_visible_obstruction_p3_H5`.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition
  (entry_congr sequence_congr_bounded packed_vectors_eq_of_entries)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_eq_of_eq rem_mul_congr_both rem_pow_congr)
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate
  (rem_add_congr rem_add_mul sum_congr_mod)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (fermat_at)
open LeanProofs.IPRA.AnalyticNumberTheory.RSA (fermat_unit_at)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (scalarVector scalar_vector_at)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiTwo (three four prime_three)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (basis_at)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis
  (basis generatorRelation generator_relation_lt)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open MonicCoefficients
  (unit_basis generator_power generator_relation coordinate_basis_sum coordinate_basis_at)

/-! ## Section 1: Cyclic Vanishing-Sum Rank-1 Contradiction Modulo `p` -/

section CyclicVanishingMinorObstruction

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem congrPw {a₁ a₂ b₁ b₂ : PTm n}
    (ha : Γ ⊢[PRAAx] a₁ ≐ a₂) (hb : Γ ⊢[PRAAx] b₁ ≐ b₂) :
    Γ ⊢[PRAAx] pw a₁ b₁ ≐ pw a₂ b₂ :=
  congrAp2 powF hb ha

private theorem up_zero {n m : ℕ} (σ : Fin n → PTm m) : Syn.up σ 0 = var 0 := rfl
private theorem up_succ {n m : ℕ} (σ : Fin n → PTm m) (i : Fin n) :
    Syn.up σ i.succ = Syn.shift (σ i) := rfl
private theorem fin1_eq {k : ℕ} : (1 : Fin (k + 2)) = Fin.succ 0 := rfl
private theorem fin2_eq {k : ℕ} : (2 : Fin (k + 3)) = Fin.succ (Fin.succ 0) := rfl
private theorem fin3_eq {k : ℕ} : (3 : Fin (k + 4)) = Fin.succ (Fin.succ (Fin.succ 0)) := rfl

private theorem shift_le_one {a : PTm n} (h : Γ ⊢[PRAAx] le one a) :
    Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift a) := by
  have h1 : (le one a).shift = le one (Syn.shift a) := by
    simp only [Fm.shift, subst_le, PTm.subst_succ, PTm.subst_zero]; rfl
  exact h1 ▸ h.shift

private theorem shift_le_two {a : PTm n} (h : Γ ⊢[PRAAx] le two a) :
    Γ.map Fm.shift ⊢[PRAAx] le two (Syn.shift a) := by
  have h1 : (le two a).shift = le two (Syn.shift a) := by
    simp only [Fm.shift, subst_le, PTm.subst_succ, PTm.subst_zero]; rfl
  exact h1 ▸ h.shift

private theorem shift_lt_fm (a b : PTm n) : (lt a b).shift = lt (Syn.shift a) (Syn.shift b) := by
  simp only [Fm.shift, subst_lt]; rfl

private theorem shift_eq_fm (a b : PTm n) : (a ≐ b).shift = (Syn.shift a ≐ Syn.shift b) := by
  simp only [Fm.shift, Fm.subst_eq]; rfl

private theorem shift_one_tm : Syn.shift (one : PTm n) = one := by
  simp only [Syn.shift, one, PTm.subst_succ, PTm.subst_zero]
private theorem shift_zero_tm : Syn.shift (zero : PTm n) = zero := PTm.subst_zero _
private theorem shift_add_tm (a b : PTm n) : Syn.shift (a + b) = Syn.shift a + Syn.shift b :=
  PTm.subst_add _ a b
private theorem shift_mul_tm (a b : PTm n) : Syn.shift (a * b) = Syn.shift a * Syn.shift b :=
  PTm.subst_mul _ a b
private theorem shift_rem_tm (a b : PTm n) :
    Syn.shift (rem a b) = rem (Syn.shift a) (Syn.shift b) := by
  simp only [Syn.shift, subst_ap2]
private theorem shift_entry_tm (S i : PTm n) :
    Syn.shift (entry S i) = entry (Syn.shift S) (Syn.shift i) := by
  simp only [Syn.shift, subst_entry]
private theorem shift_pair_tm (a b : PTm n) :
    Syn.shift (pairT a b) = pairT (Syn.shift a) (Syn.shift b) := by
  simp only [Syn.shift, subst_pairT]

private def vecEntryBody : PTm 2 := entry (var 1) (var 0)

private def vecSum (H S : PTm n) : PTm n := ap2 (sumF vecEntryBody) H S

/-- Shifted 2×2 minor vanishing modulo `p` on `1 ≤ x₁, x₂, y₁, y₂ < H`. -/
def cyclicMinorsModP (p H S : PTm n) : Fm PTm n :=
  Fm.all (le one (var 0) ⟶ lt (var 0) (Syn.shift H) ⟶
    Fm.all (le one (var 0) ⟶ lt (var 0) (Syn.shift (Syn.shift H)) ⟶
      Fm.all (le one (var 0) ⟶ lt (var 0) (Syn.shift (Syn.shift (Syn.shift H))) ⟶
        Fm.all (le one (var 0) ⟶ lt (var 0) (Syn.shift (Syn.shift (Syn.shift (Syn.shift H)))) ⟶
          rem (entry (Syn.shift (Syn.shift (Syn.shift (Syn.shift S))))
                (rem (var 3 + var 1) (Syn.shift (Syn.shift (Syn.shift (Syn.shift H))))) *
               entry (Syn.shift (Syn.shift (Syn.shift (Syn.shift S))))
                (rem (var 2 + var 0) (Syn.shift (Syn.shift (Syn.shift (Syn.shift H))))))
            (Syn.shift (Syn.shift (Syn.shift (Syn.shift p)))) ≐
          rem (entry (Syn.shift (Syn.shift (Syn.shift (Syn.shift S))))
                (rem (var 3 + var 0) (Syn.shift (Syn.shift (Syn.shift (Syn.shift H))))) *
               entry (Syn.shift (Syn.shift (Syn.shift (Syn.shift S))))
                (rem (var 2 + var 1) (Syn.shift (Syn.shift (Syn.shift (Syn.shift H))))))
            (Syn.shift (Syn.shift (Syn.shift (Syn.shift p))))))))
ipra_subst cyclicMinorsModP [subst_entry, subst_le, subst_lt, PTm.subst_add, PTm.subst_mul,
  subst_ap2, PTm.subst_succ, PTm.subst_zero, Syn.subst_shift, Syn.shift_subst]

private theorem shift_cyclicMinorsModP (p H S : PTm n) :
    (cyclicMinorsModP p H S).shift = cyclicMinorsModP (Syn.shift p) (Syn.shift H) (Syn.shift S) := by
  simp only [Fm.shift, subst_cyclicMinorsModP]; rfl

private theorem cyclic_minor_at {p H S x₁ x₂ y₁ y₂ : PTm n}
    (hmin : Γ ⊢[PRAAx] cyclicMinorsModP p H S)
    (hx₁₁ : Γ ⊢[PRAAx] le one x₁) (hx₁H : Γ ⊢[PRAAx] lt x₁ H)
    (hx₂₁ : Γ ⊢[PRAAx] le one x₂) (hx₂H : Γ ⊢[PRAAx] lt x₂ H)
    (hy₁₁ : Γ ⊢[PRAAx] le one y₁) (hy₁H : Γ ⊢[PRAAx] lt y₁ H)
    (hy₂₁ : Γ ⊢[PRAAx] le one y₂) (hy₂H : Γ ⊢[PRAAx] lt y₂ H) :
    Γ ⊢[PRAAx]
      rem (entry S (rem (x₁ + y₁) H) * entry S (rem (x₂ + y₂) H)) p ≐
      rem (entry S (rem (x₁ + y₂) H) * entry S (rem (x₂ + y₁) H)) p := by
  unfold cyclicMinorsModP at hmin
  have h1 := hmin.allE x₁
  simp only [Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_le, subst_lt,
    subst_entry, PTm.subst_add, PTm.subst_mul, subst_ap2, PTm.subst_succ, PTm.subst_zero,
    Syn.subst_var, fin1_eq, fin2_eq, fin3_eq, up_zero, up_succ,
    Syn.inst_zero, Syn.subst_inst_shift, Syn.subst_up_shift, Syn.shift_var] at h1
  have h2 := ((h1.impE hx₁₁).impE hx₁H).allE x₂
  simp only [Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_le, subst_lt,
    subst_entry, PTm.subst_add, PTm.subst_mul, subst_ap2, PTm.subst_succ, PTm.subst_zero,
    Syn.subst_var, up_zero, up_succ,
    Syn.inst_zero, Syn.subst_inst_shift, Syn.subst_up_shift, Syn.shift_var] at h2
  have h3 := ((h2.impE hx₂₁).impE hx₂H).allE y₁
  simp only [Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_le, subst_lt,
    subst_entry, PTm.subst_add, PTm.subst_mul, subst_ap2, PTm.subst_succ, PTm.subst_zero,
    Syn.subst_var, up_zero, up_succ,
    Syn.inst_zero, Syn.subst_inst_shift, Syn.subst_up_shift] at h3
  have h4 := ((h3.impE hy₁₁).impE hy₁H).allE y₂
  simp only [Fm.subst_imp, Fm.subst_eq, subst_le, subst_lt,
    subst_entry, PTm.subst_add, PTm.subst_mul, subst_ap2, PTm.subst_succ, PTm.subst_zero,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at h4
  exact (h4.impE hy₂₁).impE hy₂H

def cyclicShiftBody : PTm 2 :=
  entry (fstT (sndT (var 1))) (rem (sndT (sndT (var 1)) + var 0) (fstT (var 1)))

def cyclicShiftSum (H S x : PTm n) : PTm n :=
  ap2 (sumF cyclicShiftBody) H (pairT H (pairT S x))
ipra_subst cyclicShiftSum [subst_ap2, subst_pairT]

def cyclicTailBody : PTm 2 :=
  entry (fstT (sndT (var 1))) (rem (sndT (sndT (var 1)) + succ (var 0)) (fstT (var 1)))

def cyclicTailSum (H S x : PTm n) : PTm n :=
  ap2 (sumF cyclicTailBody) (pred H) (pairT H (pairT S x))
ipra_subst cyclicTailSum [subst_ap2, subst_pairT, PTm.subst_pred]

private theorem inst2_vecEntryBody (i S : PTm n) : inst2 vecEntryBody i S = entry S i := by
  simp only [inst2, vecEntryBody, subst_entry, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]

private theorem cyclic_shift_at (y H S x : PTm n) :
    Γ ⊢[PRAAx] inst2 cyclicShiftBody y (pairT H (pairT S x)) ≐ entry S (rem (x + y) H) := by
  ipra_eval [cyclicShiftBody, subst_entry, subst_ap2, PTm.subst_add]

private theorem cyclic_tail_at (u H S x : PTm n) :
    Γ ⊢[PRAAx] inst2 cyclicTailBody u (pairT H (pairT S x)) ≐ entry S (rem (x + succ u) H) := by
  ipra_eval [cyclicTailBody, subst_entry, subst_ap2, PTm.subst_add, PTm.subst_succ]

private theorem inst2_var1 (a b : PTm n) : inst2 (var 1 : PTm 2) a b = b := by
  simp only [inst2, Syn.subst_var, Matrix.cons_val_one, Matrix.cons_val_zero]

private theorem sum_const_eq (f : PTm 2) (N x c : PTm n)
    (hpt : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ inst2 f (var 0) (Syn.shift x) ≐ Syn.shift c)) :
    Γ ⊢[PRAAx] ap2 (sumF f) N x ≐ N * c := by
  let constB : PTm 2 := var 1
  have h1 : Γ ⊢[PRAAx] ap2 (sumF f) N x ≐ ap2 (sumF constB) N c := by
    refine sum_congr_bounded f constB x c N (.allI (.impI ?_))
    refine (hpt.allOpen.wk.impE Prf.hyp0).eqTrans ?_
    rw [show inst2 constB (var 0) (Syn.shift c) = Syn.shift c from inst2_var1 _ _]
    exact .eqRefl _
  have h2 : Γ ⊢[PRAAx] ap2 (sumF constB) N c ≐ N * c := by
    ipra_induct N using [subst_ap2, PTm.subst_mul]
    · exact (sum_zero constB c).eqTrans (zero_mul c).eqSymm
    · ipra_step [ih] with [] using [subst_ap2, PTm.subst_mul]
      refine (sum_succ' constB _ _).eqTrans ?_
      exact (congrAdd ih (by rw [inst2_var1]; exact .eqRefl _)).eqTrans (succ_mul _ _).eqSymm
  exact h1.eqTrans h2

theorem cyclic_shift_sum_eq (H S x : PTm n)
    (hH : Γ ⊢[PRAAx] le one H) (hx : Γ ⊢[PRAAx] lt x H) :
    Γ ⊢[PRAAx] cyclicShiftSum H S x ≐ ap2 (sumF vecEntryBody) H S := by
  unfold cyclicShiftSum
  have hpos := Common.pos_of_one_le hH
  let K := monus H x
  have hHK : Γ ⊢[PRAAx] H ≐ x + K := eq_add_of_le (le_of_lt hx)
  have hKH : Γ ⊢[PRAAx] K + x ≐ H := (add_comm K x).eqTrans hHK.eqSymm
  have hsplit1 : Γ ⊢[PRAAx] ap2 (sumF cyclicShiftBody) H (pairT H (pairT S x)) ≐
      ap2 (sumF cyclicShiftBody) K (pairT H (pairT S x)) +
      ap2 (sumF (offB cyclicShiftBody)) x (pairT K (pairT H (pairT S x))) :=
    (congrAp2 (sumF cyclicShiftBody) hKH.eqSymm (.eqRefl _)).eqTrans
      (sum_split cyclicShiftBody K x (pairT H (pairT S x)))
  have hsplit2 : Γ ⊢[PRAAx] ap2 (sumF vecEntryBody) H S ≐
      ap2 (sumF vecEntryBody) x S + ap2 (sumF (offB vecEntryBody)) K (pairT x S) :=
    (congrAp2 (sumF vecEntryBody) hHK (.eqRefl S)).eqTrans (sum_split vecEntryBody x K S)
  have hfirst : Γ ⊢[PRAAx] ap2 (sumF cyclicShiftBody) K (pairT H (pairT S x)) ≐
      ap2 (sumF (offB vecEntryBody)) K (pairT x S) := by
    refine sum_congr_bounded cyclicShiftBody (offB vecEntryBody) (pairT H (pairT S x)) (pairT x S) K
      (.allI (.impI ?_))
    ipra_scope y sh Δ shifting [H, S, x, K]
    have hH' : Δ ⊢[PRAAx] le one H' := (shift_le_one hH).wk
    have hxK' : Δ ⊢[PRAAx] H' ≐ x' + K' := by
      have h := hHK.shift.wk (ψ := lt y K')
      rw [shift_eq_fm, shift_add_tm] at h
      exact h
    have hyK' : Δ ⊢[PRAAx] lt y K' := Prf.hyp0
    have hxy_lt : Δ ⊢[PRAAx] lt (x' + y) H' :=
      lt_congr (.eqRefl _) hxK'.eqSymm
        (le_congr (add_succ x' y) (.eqRefl _) (add_le_add_left x' hyK'))
    have hrem := (Division.div_mod_of_lt (Common.pos_of_one_le hH') hxy_lt).andE₂
    rw [show Syn.shift (pairT H (pairT S x)) = pairT H' (pairT S' x') by rw [shift_pair_tm, shift_pair_tm],
        show Syn.shift (pairT x S) = pairT x' S' by rw [shift_pair_tm]]
    refine (cyclic_shift_at y H' S' x').eqTrans ?_
    refine (entry_congr (.eqRefl S') hrem).eqTrans ?_
    rw [← inst2_vecEntryBody]
    exact (inst2_offB_pair vecEntryBody y x' S').eqSymm
  have hsecond : Γ ⊢[PRAAx] ap2 (sumF (offB cyclicShiftBody)) x (pairT K (pairT H (pairT S x))) ≐
      ap2 (sumF vecEntryBody) x S := by
    refine sum_congr_bounded (offB cyclicShiftBody) vecEntryBody
      (pairT K (pairT H (pairT S x))) S x (.allI (.impI ?_))
    ipra_scope t sh Δ shifting [H, S, x, K]
    have ht_lt : Δ ⊢[PRAAx] lt t x' := Prf.hyp0
    have hx_lt : Δ ⊢[PRAAx] lt x' H' := shift_lt_fm x H ▸ hx.shift.wk
    have htH : Δ ⊢[PRAAx] lt t H' := lt_of_lt_of_le ht_lt (le_of_lt hx_lt)
    have hxK' : Δ ⊢[PRAAx] H' ≐ x' + K' := by
      have h := hHK.shift.wk (ψ := lt t x')
      rw [shift_eq_fm, shift_add_tm] at h
      exact h
    have hHpos' := (Common.pos_shift hpos).wk (ψ := lt t x')
    have hshift : Δ ⊢[PRAAx] rem (x' + (K' + t)) H' ≐ t := by
      have he1 : Δ ⊢[PRAAx] x' + (K' + t) ≐ H' * one + t :=
        (add_assoc x' K' t).eqSymm.eqTrans
          (congrAdd (hxK'.eqSymm.eqTrans (Common.mul_one_right H').eqSymm) (.eqRefl t))
      exact (congrAp2 remF he1 (.eqRefl H')).eqTrans
        ((rem_add_mul hHpos' one t).eqTrans (Division.div_mod_of_lt hHpos' htH).andE₂)
    rw [show Syn.shift (pairT K (pairT H (pairT S x))) = pairT K' (pairT H' (pairT S' x')) by
          rw [shift_pair_tm, shift_pair_tm, shift_pair_tm],
        inst2_vecEntryBody]
    refine (inst2_offB_pair cyclicShiftBody t K' (pairT H' (pairT S' x'))).eqTrans ?_
    refine (cyclic_shift_at (K' + t) H' S' x').eqTrans ?_
    exact entry_congr (.eqRefl S') hshift
  exact hsplit1.eqTrans ((congrAdd hfirst hsecond).eqTrans ((add_comm _ _).eqTrans hsplit2.eqSymm))

theorem cyclic_tail_sum_mod_p (p H S x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hH : Γ ⊢[PRAAx] le two H) (hx : Γ ⊢[PRAAx] lt x H)
    (hsum : Γ ⊢[PRAAx] dvd p (ap2 (sumF vecEntryBody) H S)) :
    Γ ⊢[PRAAx] rem (cyclicTailSum H S x) p ≐ rem (pred p * entry S x) p := by
  have hp2 := hp.andE₁
  have hp1 := le_trans Common.one_le_two hp2
  have hpos_p := Common.pos_of_one_le hp1
  have hH1 := le_trans Common.one_le_two hH
  have hpos_H := Common.pos_of_one_le hH1
  have hshift_sum := cyclic_shift_sum_eq H S x hH1 hx
  have hhead : Γ ⊢[PRAAx] inst2 cyclicShiftBody zero (pairT H (pairT S x)) ≐ entry S x :=
    (cyclic_shift_at zero H S x).eqTrans
      (entry_congr (.eqRefl S) ((congrAp2 remF (add_zero x) (.eqRefl H)).eqTrans
        (Division.div_mod_of_lt hpos_H hx).andE₂))
  have htail_shift : Γ ⊢[PRAAx] ap2 (sumF (shiftBody cyclicShiftBody)) (pred H) (pairT H (pairT S x)) ≐
      cyclicTailSum H S x := by
    refine sum_congr_bounded (shiftBody cyclicShiftBody) cyclicTailBody
      (pairT H (pairT S x)) (pairT H (pairT S x)) (pred H) (.allI (.impI ?_))
    rw [inst2_shiftBody, shift_pair_tm, shift_pair_tm]
    let u0 : PTm (n + 1) := var 0
    exact (cyclic_shift_at (succ u0) _ _ _).eqTrans (cyclic_tail_at u0 _ _ _).eqSymm
  have hdecomp : Γ ⊢[PRAAx] entry S x + cyclicTailSum H S x ≐ ap2 (sumF vecEntryBody) H S := by
    have hs := (congrAp2 (sumF cyclicShiftBody) hpos_H (.eqRefl _)).eqTrans
      (sum_shift cyclicShiftBody (pred H) (pairT H (pairT S x)))
    exact (congrAdd hhead.eqSymm htail_shift.eqSymm).eqTrans (hs.eqSymm.eqTrans hshift_sum)
  have hp_eq : Γ ⊢[PRAAx] p ≐ one + pred p := hpos_p.eqTrans (succ_eq_add_one _ |>.eqTrans (add_comm _ _))
  have hbal1 : Γ ⊢[PRAAx] cyclicTailSum H S x + p * entry S x ≐
      ap2 (sumF vecEntryBody) H S + pred p * entry S x := by
    refine (congrAdd (.eqRefl _) (congrMul hp_eq (.eqRefl _))).eqTrans ?_
    refine (congrAdd (.eqRefl _) ((add_mul _ _ _).eqTrans (congrAdd (one_mul _) (.eqRefl _)))).eqTrans ?_
    exact (by ipra_lc natEq hdecomp : Γ ⊢[PRAAx] cyclicTailSum H S x + (entry S x + pred p * entry S x) ≐
      ap2 (sumF vecEntryBody) H S + pred p * entry S x)
  have hremL : Γ ⊢[PRAAx] rem (cyclicTailSum H S x + p * entry S x) p ≐ rem (cyclicTailSum H S x) p :=
    (congrAp2 remF (add_comm _ _) (.eqRefl p)).eqTrans
      (rem_add_mul hpos_p (entry S x) (cyclicTailSum H S x))
  have hremR : Γ ⊢[PRAAx] rem (ap2 (sumF vecEntryBody) H S + pred p * entry S x) p ≐
      rem (pred p * entry S x) p :=
    (rem_add_congr hpos_p (hsum.eqTrans (rem_zero p).eqSymm) (.eqRefl _)).eqTrans
      (congrAp2 remF (zero_add _) (.eqRefl p))
  exact hremL.eqSymm.eqTrans ((congrAp2 remF hbal1 (.eqRefl p)).eqTrans hremR)

private theorem rem_pred_sq_one {p : PTm n} (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] rem (pred p * pred p) p ≐ rem one p := by
  have hpos := Common.pos_of_one_le hp
  refine rem_eq_of_eq hpos (k₁ := two) (k₂ := p) ?_
  have hring : Γ ⊢[PRAAx] pred p * pred p + succ (pred p) * two ≐
      one + succ (pred p) * succ (pred p) := by ipra_ring
  exact (congrAdd (.eqRefl _) (congrMul hpos.eqSymm (.eqRefl two))).eqSymm.eqTrans
    (hring.eqTrans (congrAdd (.eqRefl one) (congrMul hpos.eqSymm hpos.eqSymm)))

private theorem subst_prime_fm {n m : ℕ} (σ : Fin n → PTm m) (p : PTm n) :
    (prime p).subst σ = prime (Syn.subst σ p) := by
  simp only [prime, two, dvd, Fm.subst_and, Fm.subst_all, Fm.subst_imp, subst_neg,
    Fm.subst_eq, subst_le, subst_lt, subst_ap2, PTm.subst_succ, PTm.subst_zero,
    Syn.subst_var, up_zero, Syn.subst_up_shift]

private theorem shift_prime_fm (p : PTm n) : (prime p).shift = prime (Syn.shift p) := by
  simp only [Fm.shift, subst_prime_fm]; rfl

private theorem shift_dvd_vecSum (p H S : PTm n) :
    (dvd p (ap2 (sumF vecEntryBody) H S)).shift =
      dvd (Syn.shift p) (ap2 (sumF vecEntryBody) (Syn.shift H) (Syn.shift S)) := by
  simp only [Fm.shift, dvd, Fm.subst_eq, subst_ap2, PTm.subst_zero]; rfl

private theorem cyclic_minor_collapse_nz (p H S x₁ x₂ y₁ : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hH : Γ ⊢[PRAAx] le two H)
    (hsum : Γ ⊢[PRAAx] dvd p (ap2 (sumF vecEntryBody) H S))
    (hmin : Γ ⊢[PRAAx] cyclicMinorsModP p H S)
    (hx₁₁ : Γ ⊢[PRAAx] le one x₁) (hx₁H : Γ ⊢[PRAAx] lt x₁ H)
    (hx₂₁ : Γ ⊢[PRAAx] le one x₂) (hx₂H : Γ ⊢[PRAAx] lt x₂ H)
    (hy₁₁ : Γ ⊢[PRAAx] le one y₁) (hy₁H : Γ ⊢[PRAAx] lt y₁ H) :
    Γ ⊢[PRAAx]
      rem (entry S (rem (x₁ + y₁) H) * entry S x₂) p ≐
      rem (entry S x₁ * entry S (rem (x₂ + y₁) H)) p := by
  have hp2 := hp.andE₁
  have hp1 := le_trans Common.one_le_two hp2
  have hpos_p := Common.pos_of_one_le hp1
  let cL := entry S (rem (x₁ + y₁) H)
  let cR := entry S (rem (x₂ + y₁) H)
  let prodLBody : PTm 2 := fstT (var 1) * inst2 cyclicTailBody (var 0) (sndT (var 1))
  let prodRBody : PTm 2 := inst2 cyclicTailBody (var 0) (fstT (var 1)) * sndT (var 1)
  have hsumL : Γ ⊢[PRAAx] ap2 (sumF prodLBody) (pred H) (pairT cL (pairT H (pairT S x₂))) ≐
      cL * cyclicTailSum H S x₂ := by
    refine sum_scale_bounded prodLBody cyclicTailBody (pred H) cL (pairT H (pairT S x₂))
      (pairT cL (pairT H (pairT S x₂))) (.allI (.impI ?_))
    have hl : inst2 prodLBody (var 0) (Syn.shift (pairT cL (pairT H (pairT S x₂)))) =
        fstT (pairT (Syn.shift cL) (Syn.shift (pairT H (pairT S x₂)))) *
          inst2 cyclicTailBody (var 0) (sndT (pairT (Syn.shift cL) (Syn.shift (pairT H (pairT S x₂))))) := by
      rw [inst2]
      simp only [prodLBody, PTm.subst_mul, subst_fstT, subst_sndT, subst_inst2,
        Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [shift_pair_tm]
    rw [hl]
    exact congrMul (fst_pair _ _) (congrInst2 cyclicTailBody (.eqRefl _) (snd_pair _ _))
  have hsumR : Γ ⊢[PRAAx] ap2 (sumF prodRBody) (pred H) (pairT (pairT H (pairT S x₁)) cR) ≐
      cyclicTailSum H S x₁ * cR := by
    refine (congrAp2 (sumF prodRBody) (.eqRefl _) (.eqRefl _)).eqTrans ?_
    refine (sum_scale_bounded prodRBody cyclicTailBody (pred H) cR (pairT H (pairT S x₁))
      (pairT (pairT H (pairT S x₁)) cR) (.allI (.impI ?_))).eqTrans (mul_comm _ _)
    have hl : inst2 prodRBody (var 0) (Syn.shift (pairT (pairT H (pairT S x₁)) cR)) =
        inst2 cyclicTailBody (var 0) (fstT (pairT (Syn.shift (pairT H (pairT S x₁))) (Syn.shift cR))) *
          sndT (pairT (Syn.shift (pairT H (pairT S x₁))) (Syn.shift cR)) := by
      rw [inst2]
      simp only [prodRBody, PTm.subst_mul, subst_fstT, subst_sndT, subst_inst2,
        Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [shift_pair_tm]
    rw [hl]
    exact (congrMul (congrInst2 cyclicTailBody (.eqRefl _) (fst_pair _ _)) (snd_pair _ _)).eqTrans
      (mul_comm _ _)
  have hpt_mod : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (pred H)) ⟶
      rem (inst2 prodLBody (var 0) (Syn.shift (pairT cL (pairT H (pairT S x₂))))) (Syn.shift p) ≐
      rem (inst2 prodRBody (var 0) (Syn.shift (pairT (pairT H (pairT S x₁)) cR))) (Syn.shift p)) := by
    refine .allI (.impI ?_)
    ipra_scope u sh Δ4 shifting [p, H, S, x₁, x₂, y₁, cL, cR]
    have hu : Δ4 ⊢[PRAAx] lt u (pred H') := by
      dsimp only [u, H', sh]
      rw [show pred (Syn.shift H) = Syn.shift (pred H) from (PTm.subst_pred _ H).symm]
      exact Prf.hyp0
    have hH_4 : Δ4 ⊢[PRAAx] le two H' := (shift_le_two hH).wk
    have hmin_4 : Δ4 ⊢[PRAAx] cyclicMinorsModP p' H' S' :=
      (shift_cyclicMinorsModP p H S ▸ hmin.shift).wk
    have hx₁₁_4 : Δ4 ⊢[PRAAx] le one x₁' := (shift_le_one hx₁₁).wk
    have hx₁H_4 : Δ4 ⊢[PRAAx] lt x₁' H' := (shift_lt_fm x₁ H ▸ hx₁H.shift).wk
    have hx₂₁_4 : Δ4 ⊢[PRAAx] le one x₂' := (shift_le_one hx₂₁).wk
    have hx₂H_4 : Δ4 ⊢[PRAAx] lt x₂' H' := (shift_lt_fm x₂ H ▸ hx₂H.shift).wk
    have hy₁₁_4 : Δ4 ⊢[PRAAx] le one y₁' := (shift_le_one hy₁₁).wk
    have hy₁H_4 : Δ4 ⊢[PRAAx] lt y₁' H' := (shift_lt_fm y₁ H ▸ hy₁H.shift).wk
    have hu1 : Δ4 ⊢[PRAAx] le one (succ u) := Order.succ_le_succ (zero_le u)
    have huH : Δ4 ⊢[PRAAx] lt (succ u) H' := by
      have hpos_H' := Common.pos_of_one_le (le_trans Common.one_le_two hH_4)
      exact lt_congr (.eqRefl _) hpos_H'.eqSymm (Order.succ_le_succ hu)
    have hm := cyclic_minor_at hmin_4 hx₁₁_4 hx₁H_4 hx₂₁_4 hx₂H_4 hy₁₁_4 hy₁H_4 hu1 huH
    have hcL_eq : cL' = entry S' (rem (x₁' + y₁') H') := by
      dsimp only [cL', cL, sh]; rw [shift_entry_tm, shift_rem_tm, shift_add_tm]
    have hcR_eq : cR' = entry S' (rem (x₂' + y₁') H') := by
      dsimp only [cR', cR, sh]; rw [shift_entry_tm, shift_rem_tm, shift_add_tm]
    have hL_term : Δ4 ⊢[PRAAx]
        inst2 prodLBody u (pairT cL' (pairT H' (pairT S' x₂'))) ≐
          entry S' (rem (x₁' + y₁') H') * entry S' (rem (x₂' + succ u) H') := by
      have hl : inst2 prodLBody u (pairT cL' (pairT H' (pairT S' x₂'))) =
          fstT (pairT cL' (pairT H' (pairT S' x₂'))) *
            inst2 cyclicTailBody u (sndT (pairT cL' (pairT H' (pairT S' x₂')))) := by
        rw [inst2]
        simp only [prodLBody, PTm.subst_mul, subst_fstT, subst_sndT, subst_inst2,
          Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hl, ← hcL_eq]
      exact congrMul (fst_pair _ _)
        ((congrInst2 cyclicTailBody (.eqRefl u) (snd_pair _ _)).eqTrans (cyclic_tail_at u H' S' x₂'))
    have hR_term : Δ4 ⊢[PRAAx]
        inst2 prodRBody u (pairT (pairT H' (pairT S' x₁')) cR') ≐
          entry S' (rem (x₁' + succ u) H') * entry S' (rem (x₂' + y₁') H') := by
      have hl : inst2 prodRBody u (pairT (pairT H' (pairT S' x₁')) cR') =
          inst2 cyclicTailBody u (fstT (pairT (pairT H' (pairT S' x₁')) cR')) *
            sndT (pairT (pairT H' (pairT S' x₁')) cR') := by
        rw [inst2]
        simp only [prodRBody, PTm.subst_mul, subst_fstT, subst_sndT, subst_inst2,
          Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hl, ← hcR_eq]
      exact congrMul
        ((congrInst2 cyclicTailBody (.eqRefl u) (fst_pair _ _)).eqTrans (cyclic_tail_at u H' S' x₁'))
        (snd_pair _ _)
    rw [show Syn.shift (pairT cL (pairT H (pairT S x₂))) = pairT cL' (pairT H' (pairT S' x₂')) by
          simp only [shift_pair_tm]; rfl,
        show Syn.shift (pairT (pairT H (pairT S x₁)) cR) = pairT (pairT H' (pairT S' x₁')) cR' by
          simp only [shift_pair_tm]; rfl]
    exact (congrAp2 remF hL_term (.eqRefl p')).eqTrans
      (hm.eqTrans (congrAp2 remF hR_term (.eqRefl p')).eqSymm)
  have hsum_mod := sum_congr_mod prodLBody prodRBody hpos_p hpt_mod
  have htail_mod : Γ ⊢[PRAAx] rem (cL * cyclicTailSum H S x₂) p ≐
      rem (cyclicTailSum H S x₁ * cR) p :=
    (congrAp2 remF hsumL (.eqRefl p)).eqSymm.eqTrans
      (hsum_mod.eqTrans (congrAp2 remF hsumR (.eqRefl p)))
  have ht1 := cyclic_tail_sum_mod_p p H S x₁ hp hH hx₁H hsum
  have ht2 := cyclic_tail_sum_mod_p p H S x₂ hp hH hx₂H hsum
  have hstep1 := (rem_mul_congr_both hpos_p (.eqRefl (rem cL p)) ht2).eqSymm.eqTrans
    (htail_mod.eqTrans (rem_mul_congr_both hpos_p ht1 (.eqRefl (rem cR p))))
  have hstep2 := Foundations.ChineseRemainder.rem_mul_right_congr (pred p) hpos_p hstep1
  have hpred1 : Γ ⊢[PRAAx] rem (pred p * pred p) p ≐ rem one p := rem_pred_sq_one hp1
  have hcancelL : Γ ⊢[PRAAx] rem ((cL * (pred p * entry S x₂)) * pred p) p ≐
      rem (cL * entry S x₂) p := by
    have ha : Γ ⊢[PRAAx] (cL * (pred p * entry S x₂)) * pred p ≐
        (cL * entry S x₂) * (pred p * pred p) := by ipra_ring
    exact (congrAp2 remF ha (.eqRefl p)).eqTrans
      ((rem_mul_congr_both hpos_p (.eqRefl _) hpred1).eqTrans
        (congrAp2 remF (Common.mul_one_right _) (.eqRefl p)))
  have hcancelR : Γ ⊢[PRAAx] rem (((pred p * entry S x₁) * cR) * pred p) p ≐
      rem (entry S x₁ * cR) p := by
    have ha : Γ ⊢[PRAAx] ((pred p * entry S x₁) * cR) * pred p ≐
        (entry S x₁ * cR) * (pred p * pred p) := by ipra_ring
    exact (congrAp2 remF ha (.eqRefl p)).eqTrans
      ((rem_mul_congr_both hpos_p (.eqRefl _) hpred1).eqTrans
        (congrAp2 remF (Common.mul_one_right _) (.eqRefl p)))
  exact hcancelL.eqSymm.eqTrans (hstep2.eqTrans hcancelR)

theorem cyclic_minor_sum_collapse (p H S : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hH : Γ ⊢[PRAAx] le two H)
    (hsum : Γ ⊢[PRAAx] dvd p (ap2 (sumF vecEntryBody) H S))
    (hmin : Γ ⊢[PRAAx] cyclicMinorsModP p H S) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift H) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift H)) ⟶
        rem (entry (Syn.shift (Syn.shift S))
              (rem (var 1 + var 0) (Syn.shift (Syn.shift H))) *
             entry (Syn.shift (Syn.shift S)) zero) (Syn.shift (Syn.shift p)) ≐
        rem (entry (Syn.shift (Syn.shift S)) (var 1) *
             entry (Syn.shift (Syn.shift S)) (var 0)) (Syn.shift (Syn.shift p)))) := by
  refine .allI (.impI ?_)
  ipra_scope x' sh1 Δ1 shifting [p, H, S]
  have hxH1 : Δ1 ⊢[PRAAx] lt x' H' := Prf.hyp0
  have hp1 : Δ1 ⊢[PRAAx] prime p' := (shift_prime_fm p ▸ hp.shift).wk
  have hH1 : Δ1 ⊢[PRAAx] le two H' := (shift_le_two hH).wk
  have hsum1 : Δ1 ⊢[PRAAx] dvd p' (ap2 (sumF vecEntryBody) H' S') :=
    (shift_dvd_vecSum p H S ▸ hsum.shift).wk
  have hmin1 : Δ1 ⊢[PRAAx] cyclicMinorsModP p' H' S' :=
    (shift_cyclicMinorsModP p H S ▸ hmin.shift).wk
  refine .allI (.impI ?_)
  ipra_scope y sh2 Δ2 shifting [p', H', S', x']
  let p2 : PTm (n + 2) := p''
  let H2 : PTm (n + 2) := H''
  let S2 : PTm (n + 2) := S''
  let x2 : PTm (n + 2) := x''
  have hxH2 : Δ2 ⊢[PRAAx] lt x2 H2 := (shift_lt_fm x' H' ▸ hxH1.shift).wk
  have hyH2 : Δ2 ⊢[PRAAx] lt y H2 := Prf.hyp0
  have hp2 : Δ2 ⊢[PRAAx] prime p2 := (shift_prime_fm p' ▸ hp1.shift).wk
  have hH2 : Δ2 ⊢[PRAAx] le two H2 := (shift_le_two hH1).wk
  have hsum2 : Δ2 ⊢[PRAAx] dvd p2 (ap2 (sumF vecEntryBody) H2 S2) :=
    (shift_dvd_vecSum p' H' S' ▸ hsum1.shift).wk
  have hmin2 : Δ2 ⊢[PRAAx] cyclicMinorsModP p2 H2 S2 :=
    (shift_cyclicMinorsModP p' H' S' ▸ hmin1.shift).wk
  have hp2_1 := le_trans Common.one_le_two hp2.andE₁
  have hpos_p2 := Common.pos_of_one_le hp2_1
  have hH2_1 := le_trans Common.one_le_two hH2
  have hpos_H2 := Common.pos_of_one_le hH2_1
  refine .orE (zero_or_succ x2) ?_ ?_
  · have hx0 := Prf.hyp0 (Ax := PRAAx) (Γ := Δ2) (φ := x2 ≐ zero)
    have hr := (congrAp2 remF ((congrAdd hx0 (.eqRefl y)).eqTrans (zero_add y)) (.eqRefl H2)).eqTrans
      (Division.div_mod_of_lt hpos_H2.wk hyH2.wk).andE₂
    exact congrAp2 remF ((congrMul (entry_congr (.eqRefl S2) hr) (.eqRefl _)).eqTrans
      ((mul_comm _ _).eqTrans (congrMul (entry_congr (.eqRefl S2) hx0.eqSymm) (.eqRefl _)))) (.eqRefl p2)
  · refine .orE (zero_or_succ y) ?_ ?_
    · have hy0 := Prf.hyp0 (Ax := PRAAx) (Γ := (x2 ≐ succ (pred x2)) :: Δ2) (φ := y ≐ zero)
      have hr := (congrAp2 remF ((congrAdd (.eqRefl x2) hy0).eqTrans (add_zero x2)) (.eqRefl H2)).eqTrans
        (Division.div_mod_of_lt hpos_H2.wk.wk hxH2.wk.wk).andE₂
      exact congrAp2 remF (congrMul (entry_congr (.eqRefl S2) hr) (entry_congr (.eqRefl S2) hy0.eqSymm))
        (.eqRefl p2)
    · let Γ3 : List (Fm PTm (n + 2)) := (y ≐ succ (pred y)) :: (x2 ≐ succ (pred x2)) :: Δ2
      have hx₁ : Γ3 ⊢[PRAAx] le one x2 :=
        le_congr (.eqRefl one) Prf.hyp1.eqSymm (Order.succ_le_succ (zero_le (pred x2)))
      have hy₁ : Γ3 ⊢[PRAAx] le one y :=
        le_congr (.eqRefl one) Prf.hyp0.eqSymm (Order.succ_le_succ (zero_le (pred y)))
      have hxH2' : Γ3 ⊢[PRAAx] lt x2 H2 := hxH2.wk.wk
      have hyH2' : Γ3 ⊢[PRAAx] lt y H2 := hyH2.wk.wk
      have hp2' : Γ3 ⊢[PRAAx] prime p2 := hp2.wk.wk
      have hH2' : Γ3 ⊢[PRAAx] le two H2 := hH2.wk.wk
      have hsum2' : Γ3 ⊢[PRAAx] dvd p2 (ap2 (sumF vecEntryBody) H2 S2) := hsum2.wk.wk
      have hmin2' : Γ3 ⊢[PRAAx] cyclicMinorsModP p2 H2 S2 := hmin2.wk.wk
      have hpos_p2' : Γ3 ⊢[PRAAx] p2 ≐ succ (pred p2) := hpos_p2.wk.wk
      have hp2_1' : Γ3 ⊢[PRAAx] le one p2 := hp2_1.wk.wk
      let prodLBody2 : PTm 2 := fstT (var 1) * inst2 cyclicTailBody (var 0) (sndT (var 1))
      let prodRBody2 : PTm 2 := fstT (var 1) * inst2 cyclicTailBody (var 0) (sndT (var 1))
      let cL2 := entry S2 (rem (x2 + y) H2)
      let cR2 := entry S2 x2
      have hsumL2 : Γ3 ⊢[PRAAx] ap2 (sumF prodLBody2) (pred H2) (pairT cL2 (pairT H2 (pairT S2 zero))) ≐
          cL2 * cyclicTailSum H2 S2 zero := by
        refine sum_scale_bounded prodLBody2 cyclicTailBody (pred H2) cL2 (pairT H2 (pairT S2 zero))
          (pairT cL2 (pairT H2 (pairT S2 zero))) (.allI (.impI ?_))
        have hl : inst2 prodLBody2 (var 0) (Syn.shift (pairT cL2 (pairT H2 (pairT S2 zero)))) =
            fstT (pairT (Syn.shift cL2) (Syn.shift (pairT H2 (pairT S2 zero)))) *
              inst2 cyclicTailBody (var 0) (sndT (pairT (Syn.shift cL2) (Syn.shift (pairT H2 (pairT S2 zero))))) := by
          rw [inst2]
          simp only [prodLBody2, PTm.subst_mul, subst_fstT, subst_sndT, subst_inst2,
            Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [shift_pair_tm]
        rw [hl]
        exact congrMul (fst_pair _ _) (congrInst2 cyclicTailBody (.eqRefl _) (snd_pair _ _))
      have hsumR2 : Γ3 ⊢[PRAAx] ap2 (sumF prodRBody2) (pred H2) (pairT cR2 (pairT H2 (pairT S2 y))) ≐
          cR2 * cyclicTailSum H2 S2 y := by
        refine sum_scale_bounded prodRBody2 cyclicTailBody (pred H2) cR2 (pairT H2 (pairT S2 y))
          (pairT cR2 (pairT H2 (pairT S2 y))) (.allI (.impI ?_))
        have hl : inst2 prodRBody2 (var 0) (Syn.shift (pairT cR2 (pairT H2 (pairT S2 y)))) =
            fstT (pairT (Syn.shift cR2) (Syn.shift (pairT H2 (pairT S2 y)))) *
              inst2 cyclicTailBody (var 0) (sndT (pairT (Syn.shift cR2) (Syn.shift (pairT H2 (pairT S2 y))))) := by
          rw [inst2]
          simp only [prodRBody2, PTm.subst_mul, subst_fstT, subst_sndT, subst_inst2,
            Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [shift_pair_tm]
        rw [hl]
        exact congrMul (fst_pair _ _) (congrInst2 cyclicTailBody (.eqRefl _) (snd_pair _ _))
      have hpt2 : Γ3 ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (pred H2)) ⟶
          rem (inst2 prodLBody2 (var 0) (Syn.shift (pairT cL2 (pairT H2 (pairT S2 zero))))) (Syn.shift p2) ≐
          rem (inst2 prodRBody2 (var 0) (Syn.shift (pairT cR2 (pairT H2 (pairT S2 y))))) (Syn.shift p2)) := by
        refine .allI (.impI ?_)
        ipra_scope u sh3 Δ5 shifting [p2, H2, S2, x2, y, cL2, cR2]
        have hu : Δ5 ⊢[PRAAx] lt u (pred H2') := by
          dsimp only [u, H2', sh3]
          rw [show pred (Syn.shift H2) = Syn.shift (pred H2) from (PTm.subst_pred _ H2).symm]
          exact Prf.hyp0
        have hp2'' : Δ5 ⊢[PRAAx] prime p2' := (shift_prime_fm p2 ▸ hp2'.shift).wk
        have hH2'' : Δ5 ⊢[PRAAx] le two H2' := (shift_le_two hH2').wk
        have hsum2'' : Δ5 ⊢[PRAAx] dvd p2' (ap2 (sumF vecEntryBody) H2' S2') :=
          (shift_dvd_vecSum p2 H2 S2 ▸ hsum2'.shift).wk
        have hmin2'' : Δ5 ⊢[PRAAx] cyclicMinorsModP p2' H2' S2' :=
          (shift_cyclicMinorsModP p2 H2 S2 ▸ hmin2'.shift).wk
        have hx₁'' : Δ5 ⊢[PRAAx] le one x2' := (shift_le_one hx₁).wk
        have hxH2'' : Δ5 ⊢[PRAAx] lt x2' H2' := (shift_lt_fm x2 H2 ▸ hxH2'.shift).wk
        have hy₁'' : Δ5 ⊢[PRAAx] le one y' := (shift_le_one hy₁).wk
        have hyH2'' : Δ5 ⊢[PRAAx] lt y' H2' := (shift_lt_fm y H2 ▸ hyH2'.shift).wk
        have hu1 : Δ5 ⊢[PRAAx] le one (succ u) := Order.succ_le_succ (zero_le u)
        have huH : Δ5 ⊢[PRAAx] lt (succ u) H2' := by
          have hpos_H' := Common.pos_of_one_le (le_trans Common.one_le_two hH2'')
          exact lt_congr (.eqRefl _) hpos_H'.eqSymm (Order.succ_le_succ hu)
        have hc := cyclic_minor_collapse_nz p2' H2' S2' x2' (succ u) y'
          hp2'' hH2'' hsum2'' hmin2'' hx₁'' hxH2'' hu1 huH hy₁'' hyH2''
        have hpos_H'' := Common.pos_of_one_le (le_trans Common.one_le_two hH2'')
        have hzu : Δ5 ⊢[PRAAx] rem (zero + succ u) H2' ≐ succ u :=
          (congrAp2 remF (zero_add (succ u)) (.eqRefl H2')).eqTrans
            (Division.div_mod_of_lt hpos_H'' huH).andE₂
        have hyu : Δ5 ⊢[PRAAx] rem (succ u + y') H2' ≐ rem (y' + succ u) H2' :=
          congrAp2 remF (add_comm (succ u) y') (.eqRefl H2')
        have hcL2_eq : cL2' = entry S2' (rem (x2' + y') H2') := by
          dsimp only [cL2', cL2, sh3]; rw [shift_entry_tm, shift_rem_tm, shift_add_tm]
        have hcR2_eq : cR2' = entry S2' x2' := by
          dsimp only [cR2', cR2, sh3]; rw [shift_entry_tm]
        have hL_t : Δ5 ⊢[PRAAx]
            inst2 prodLBody2 u (pairT cL2' (pairT H2' (pairT S2' zero))) ≐
              entry S2' (rem (x2' + y') H2') * entry S2' (rem (zero + succ u) H2') := by
          have hl : inst2 prodLBody2 u (pairT cL2' (pairT H2' (pairT S2' zero))) =
              fstT (pairT cL2' (pairT H2' (pairT S2' zero))) *
                inst2 cyclicTailBody u (sndT (pairT cL2' (pairT H2' (pairT S2' zero)))) := by
            rw [inst2]
            simp only [prodLBody2, PTm.subst_mul, subst_fstT, subst_sndT, subst_inst2,
              Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [hl, ← hcL2_eq]
          exact congrMul (fst_pair _ _)
            ((congrInst2 cyclicTailBody (.eqRefl u) (snd_pair _ _)).eqTrans (cyclic_tail_at u H2' S2' zero))
        have hR_t : Δ5 ⊢[PRAAx]
            inst2 prodRBody2 u (pairT cR2' (pairT H2' (pairT S2' y'))) ≐
              entry S2' x2' * entry S2' (rem (y' + succ u) H2') := by
          have hl : inst2 prodRBody2 u (pairT cR2' (pairT H2' (pairT S2' y'))) =
              fstT (pairT cR2' (pairT H2' (pairT S2' y'))) *
                inst2 cyclicTailBody u (sndT (pairT cR2' (pairT H2' (pairT S2' y')))) := by
            rw [inst2]
            simp only [prodRBody2, PTm.subst_mul, subst_fstT, subst_sndT, subst_inst2,
              Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [hl, ← hcR2_eq]
          exact congrMul (fst_pair _ _)
            ((congrInst2 cyclicTailBody (.eqRefl u) (snd_pair _ _)).eqTrans (cyclic_tail_at u H2' S2' y'))
        have hm' : Δ5 ⊢[PRAAx]
            rem (entry S2' (rem (x2' + y') H2') * entry S2' (rem (zero + succ u) H2')) p2' ≐
            rem (entry S2' x2' * entry S2' (rem (y' + succ u) H2')) p2' := by
          refine (congrAp2 remF (congrMul (.eqRefl _) (entry_congr (.eqRefl S2') hzu)) (.eqRefl p2')).eqTrans ?_
          refine hc.eqTrans ?_
          exact congrAp2 remF (congrMul (.eqRefl _) (entry_congr (.eqRefl S2') hyu)) (.eqRefl p2')
        rw [show Syn.shift (pairT cL2 (pairT H2 (pairT S2 zero))) = pairT cL2' (pairT H2' (pairT S2' zero)) by
              simp only [shift_pair_tm, shift_zero_tm]; rfl,
            show Syn.shift (pairT cR2 (pairT H2 (pairT S2 y))) = pairT cR2' (pairT H2' (pairT S2' y')) by
              simp only [shift_pair_tm]; rfl]
        exact (congrAp2 remF hL_t (.eqRefl p2')).eqTrans
          (hm'.eqTrans (congrAp2 remF hR_t (.eqRefl p2')).eqSymm)
      have hsum_mod2 := sum_congr_mod prodLBody2 prodRBody2 hpos_p2' hpt2
      have htail_mod2 : Γ3 ⊢[PRAAx] rem (cL2 * cyclicTailSum H2 S2 zero) p2 ≐
          rem (cR2 * cyclicTailSum H2 S2 y) p2 :=
        (congrAp2 remF hsumL2 (.eqRefl p2)).eqSymm.eqTrans
          (hsum_mod2.eqTrans (congrAp2 remF hsumR2 (.eqRefl p2)))
      have ht0 := cyclic_tail_sum_mod_p p2 H2 S2 zero hp2' hH2'
        (le_trans Common.one_le_two hH2') hsum2'
      have hty := cyclic_tail_sum_mod_p p2 H2 S2 y hp2' hH2' hyH2' hsum2'
      have hstep1 := (rem_mul_congr_both hpos_p2' (.eqRefl (rem cL2 p2)) ht0).eqSymm.eqTrans
        (htail_mod2.eqTrans (rem_mul_congr_both hpos_p2' (.eqRefl (rem cR2 p2)) hty))
      have hstep2 := Foundations.ChineseRemainder.rem_mul_right_congr (pred p2) hpos_p2' hstep1
      have hpred1 : Γ3 ⊢[PRAAx] rem (pred p2 * pred p2) p2 ≐ rem one p2 := rem_pred_sq_one hp2_1'
      have hcancelL : Γ3 ⊢[PRAAx] rem ((cL2 * (pred p2 * entry S2 zero)) * pred p2) p2 ≐
          rem (cL2 * entry S2 zero) p2 := by
        have ha : Γ3 ⊢[PRAAx] (cL2 * (pred p2 * entry S2 zero)) * pred p2 ≐
            (cL2 * entry S2 zero) * (pred p2 * pred p2) := by ipra_ring
        exact (congrAp2 remF ha (.eqRefl p2)).eqTrans
          ((rem_mul_congr_both hpos_p2' (.eqRefl _) hpred1).eqTrans
            (congrAp2 remF (Common.mul_one_right _) (.eqRefl p2)))
      have hcancelR : Γ3 ⊢[PRAAx] rem ((cR2 * (pred p2 * entry S2 y)) * pred p2) p2 ≐
          rem (cR2 * entry S2 y) p2 := by
        have ha : Γ3 ⊢[PRAAx] (cR2 * (pred p2 * entry S2 y)) * pred p2 ≐
            (cR2 * entry S2 y) * (pred p2 * pred p2) := by ipra_ring
        exact (congrAp2 remF ha (.eqRefl p2)).eqTrans
          ((rem_mul_congr_both hpos_p2' (.eqRefl _) hpred1).eqTrans
            (congrAp2 remF (Common.mul_one_right _) (.eqRefl p2)))
      exact hcancelL.eqSymm.eqTrans (hstep2.eqTrans hcancelR)

private theorem shift_collapse_fm (p H S : PTm n) :
    (Fm.all (lt (var 0) (Syn.shift H) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift H)) ⟶
        rem (entry (Syn.shift (Syn.shift S))
              (rem (var 1 + var 0) (Syn.shift (Syn.shift H))) *
             entry (Syn.shift (Syn.shift S)) zero) (Syn.shift (Syn.shift p)) ≐
        rem (entry (Syn.shift (Syn.shift S)) (var 1) *
             entry (Syn.shift (Syn.shift S)) (var 0)) (Syn.shift (Syn.shift p))))).shift =
    Fm.all (lt (var 0) (Syn.shift (Syn.shift H)) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift (Syn.shift H))) ⟶
        rem (entry (Syn.shift (Syn.shift (Syn.shift S)))
              (rem (var 1 + var 0) (Syn.shift (Syn.shift (Syn.shift H)))) *
             entry (Syn.shift (Syn.shift (Syn.shift S))) zero) (Syn.shift (Syn.shift (Syn.shift p))) ≐
        rem (entry (Syn.shift (Syn.shift (Syn.shift S))) (var 1) *
             entry (Syn.shift (Syn.shift (Syn.shift S))) (var 0)) (Syn.shift (Syn.shift (Syn.shift p))))) := by
  simp only [Fm.shift, Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_entry,
    PTm.subst_add, PTm.subst_mul, subst_ap2, PTm.subst_zero, Syn.subst_var, up_zero, up_succ,
    fin1_eq, Syn.subst_up_shift, Syn.shift_var]; rfl

private theorem collapse_at {p H S x y : PTm n}
    (hcoll : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift H) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift H)) ⟶
        rem (entry (Syn.shift (Syn.shift S))
              (rem (var 1 + var 0) (Syn.shift (Syn.shift H))) *
             entry (Syn.shift (Syn.shift S)) zero) (Syn.shift (Syn.shift p)) ≐
        rem (entry (Syn.shift (Syn.shift S)) (var 1) *
             entry (Syn.shift (Syn.shift S)) (var 0)) (Syn.shift (Syn.shift p)))))
    (hx : Γ ⊢[PRAAx] lt x H) (hy : Γ ⊢[PRAAx] lt y H) :
    Γ ⊢[PRAAx]
      rem (entry S (rem (x + y) H) * entry S zero) p ≐
      rem (entry S x * entry S y) p := by
  have h1 := hcoll.allE x
  simp only [Fm.subst_imp, Fm.subst_all, Fm.subst_eq, subst_lt, subst_entry, PTm.subst_add,
    PTm.subst_mul, subst_ap2, PTm.subst_zero, Syn.subst_var, fin1_eq, up_zero, up_succ,
    Syn.inst_zero, Syn.subst_inst_shift, Syn.subst_up_shift] at h1
  have h2 := (h1.impE hx).allE y
  simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_entry, PTm.subst_add,
    PTm.subst_mul, subst_ap2, PTm.subst_zero, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift] at h2
  exact h2.impE hy

private theorem mul_invMod_self {q a : PTm n} (hq : Γ ⊢[PRAAx] prime q)
    (hna : Γ ⊢[PRAAx] neg (dvd q a)) :
    Γ ⊢[PRAAx] rem (a * pw a (pred (pred q))) q ≐ one := by
  have hpos := Common.pos_of_one_le (le_trans Common.one_le_two hq.andE₁)
  have hss := prime_eq_succ_succ hq
  have hp1 : Γ ⊢[PRAAx] pred q ≐ succ (monus q two) :=
    (congrPred hss).eqTrans (pred_succ _)
  have hp2 : Γ ⊢[PRAAx] pred (pred q) ≐ monus q two :=
    (congrPred hp1).eqTrans (pred_succ _)
  have hpp : Γ ⊢[PRAAx] pred q ≐ succ (pred (pred q)) :=
    hp1.eqTrans (congrSucc hp2.eqSymm)
  have hmul : Γ ⊢[PRAAx] pw a (pred q) ≐ a * pw a (pred (pred q)) :=
    (congrPw (.eqRefl a) hpp).eqTrans ((pw_succ a _).eqTrans (mul_comm _ _))
  exact (congrAp2 remF hmul.eqSymm (.eqRefl q)).eqTrans
    ((fermat_unit_at hq hna).eqTrans (Division.div_mod_of_lt hpos hq.andE₁).andE₂)

/-- Modular rank-1 impossibility theorem: over prime `p` and prime `H` with `p ∤ H`
and `H ∤ (p - 1)`, no `H`-periodic sequence `S` with `p ∣ ∑_{i<H} S[i]` and some nonzero
entry `S[r₀] ≢ 0 (mod p)` can satisfy all shifted 2×2 minor congruences mod `p`. -/
theorem cyclic_rank_one_contradiction (p H S r₀ : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hH : Γ ⊢[PRAAx] prime H)
    (ndpH : Γ ⊢[PRAAx] neg (dvd p H)) (ndHp : Γ ⊢[PRAAx] neg (dvd H (pred p)))
    (hsum : Γ ⊢[PRAAx] dvd p (ap2 (sumF vecEntryBody) H S))
    (hmin : Γ ⊢[PRAAx] cyclicMinorsModP p H S)
    (hr₀ : Γ ⊢[PRAAx] lt r₀ H) (hSr₀ : Γ ⊢[PRAAx] neg (dvd p (entry S r₀))) :
    Γ ⊢[PRAAx] Fm.bot := by
  have hp2 := hp.andE₁
  have hp1 := le_trans Common.one_le_two hp2
  have hpos_p := Common.pos_of_one_le hp1
  have hH2 := hH.andE₁
  have hH1 := le_trans Common.one_le_two hH2
  have hpos_H := Common.pos_of_one_le hH1
  have hcoll := cyclic_minor_sum_collapse p H S hp hH2 hsum hmin
  -- Step 1: p ∤ S[0].
  have hS0 : Γ ⊢[PRAAx] neg (dvd p (entry S zero)) := by
    refine .impI ?_
    have hc := (collapse_at hcoll hr₀ hr₀).wk (ψ := dvd p (entry S zero))
    have hlhs : _ ⊢[PRAAx] rem (entry S (rem (r₀ + r₀) H) * entry S zero) p ≐ zero :=
      (rem_mul_congr_both hpos_p.wk (.eqRefl _) (Prf.hyp0.eqTrans (rem_zero p).eqSymm)).eqTrans
        ((congrAp2 remF (mul_zero _) (.eqRefl p)).eqTrans (rem_zero p))
    have hdvd2 : _ ⊢[PRAAx] dvd p (entry S r₀ * entry S r₀) := hc.eqSymm.eqTrans hlhs
    exact .orE (euclid_lemma_at hp.wk hdvd2) (hSr₀.wk.wk.impE Prf.hyp0) (hSr₀.wk.wk.impE Prf.hyp0)
  -- Step 2: Inverse v₀ of S[0] mod p and ratio ζ := rem (S[1] * v₀) p.
  let v₀ := pw (entry S zero) (pred (pred p))
  let ζ := rem (entry S one * v₀) p
  have hv₀ : Γ ⊢[PRAAx] rem (entry S zero * v₀) p ≐ one := mul_invMod_self hp hS0
  -- Step 3: ∀ k, S[k mod H] ≡ ζ^k · S[0] (mod p).
  have hpow : Γ ⊢[PRAAx] Fm.all (rem (entry (Syn.shift S) (rem (var 0) (Syn.shift H))) (Syn.shift p) ≐
      rem (pw (Syn.shift ζ) (var 0) * entry (Syn.shift S) zero) (Syn.shift p)) := by
    refine PRA.qfInd _ trivial ?_ ?_
    · have hz : Γ ⊢[PRAAx] entry S (rem zero H) ≐ entry S zero :=
        entry_congr (.eqRefl S) (rem_zero H)
      have hp0 : Γ ⊢[PRAAx] pw ζ zero * entry S zero ≐ entry S zero :=
        (congrMul (pw_zero ζ) (.eqRefl _)).eqTrans (one_mul _)
      simp only [Fm.subst_eq, subst_ap2, subst_entry, PTm.subst_mul, PTm.subst_zero,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      exact (congrAp2 remF hz (.eqRefl p)).eqTrans (congrAp2 remF hp0.eqSymm (.eqRefl p))
    · ipra_ind_simp [subst_entry, subst_ap2, PTm.subst_succ, PTm.subst_zero, PTm.subst_mul,
        Syn.subst_repl_shift]
      ipra_scope k sh Δ1 shifting [p, H, S, v₀, ζ]
      have hH2' : Δ1 ⊢[PRAAx] le two H' := (shift_le_two hH2).wk
      have hH' := le_trans Common.one_le_two hH2'
      have hpos_H' := Common.pos_of_one_le hH'
      have hp' : Δ1 ⊢[PRAAx] prime p' := (shift_prime_fm p ▸ hp.shift).wk
      have hp1' := le_trans Common.one_le_two hp'.andE₁
      have hpos_p' := Common.pos_of_one_le hp1'
      have hrem_lt : Δ1 ⊢[PRAAx] lt (rem k H') H' := (div_mod_at hpos_H').andE₂
      have h1lt : Δ1 ⊢[PRAAx] lt one H' := hH2'
      have hcoll' : Δ1 ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift H') ⟶
          Fm.all (lt (var 0) (Syn.shift (Syn.shift H')) ⟶
            rem (entry (Syn.shift (Syn.shift S'))
                  (rem (var 1 + var 0) (Syn.shift (Syn.shift H'))) *
                 entry (Syn.shift (Syn.shift S')) zero) (Syn.shift (Syn.shift p')) ≐
            rem (entry (Syn.shift (Syn.shift S')) (var 1) *
                 entry (Syn.shift (Syn.shift S')) (var 0)) (Syn.shift (Syn.shift p')))) :=
        (shift_collapse_fm p H S ▸ hcoll.shift).wk
      have hc := collapse_at hcoll' hrem_lt h1lt
      have hstep_mod : Δ1 ⊢[PRAAx] rem (rem k H' + one) H' ≐ rem (succ k) H' := by
        have hkdiv := (div_mod_at (x := k) hpos_H').andE₁
        refine rem_eq_of_eq hpos_H' (k₁ := quo k H') (k₂ := zero) ?_
        have hs1 : Δ1 ⊢[PRAAx] rem k H' + one + H' * quo k H' ≐ succ (H' * quo k H' + rem k H') := by
          ipra_ring
        have hs2 : Δ1 ⊢[PRAAx] succ (H' * quo k H' + rem k H') ≐ succ k + H' * zero :=
          (congrSucc hkdiv.eqSymm).eqTrans ((add_zero (succ k)).eqSymm.eqTrans (congrAdd (.eqRefl _) (mul_zero H').eqSymm))
        exact hs1.eqTrans hs2
      have hstep_entry : Δ1 ⊢[PRAAx]
          rem (entry S' (rem (succ k) H') * entry S' zero) p' ≐
            rem ((pw ζ' k * entry S' zero) * entry S' one) p' := by
        refine (congrAp2 remF (congrMul (entry_congr (.eqRefl S') hstep_mod.eqSymm) (.eqRefl _)) (.eqRefl p')).eqTrans ?_
        refine hc.eqTrans ?_
        exact rem_mul_congr_both hpos_p' Prf.hyp0 (.eqRefl _)
      have hv₀' : Δ1 ⊢[PRAAx] rem (entry S' zero * v₀') p' ≐ one := by
        have h := hv₀.shift.wk (ψ := rem (entry S' (rem k H')) p' ≐ rem (pw ζ' k * entry S' zero) p')
        rw [shift_eq_fm, shift_rem_tm, shift_mul_tm, shift_entry_tm, shift_zero_tm, shift_one_tm] at h
        exact h
      have hmul_v0 := Foundations.ChineseRemainder.rem_mul_right_congr v₀' hpos_p' hstep_entry
      have hL : Δ1 ⊢[PRAAx] rem ((entry S' (rem (succ k) H') * entry S' zero) * v₀') p' ≐
          rem (entry S' (rem (succ k) H')) p' := by
        have hass : Δ1 ⊢[PRAAx] (entry S' (rem (succ k) H') * entry S' zero) * v₀' ≐
            entry S' (rem (succ k) H') * (entry S' zero * v₀') := by ipra_ring
        have h1_p : Δ1 ⊢[PRAAx] rem (entry S' zero * v₀') p' ≐ rem one p' :=
          hv₀'.eqTrans (Division.div_mod_of_lt hpos_p' hp'.andE₁).andE₂.eqSymm
        exact (congrAp2 remF hass (.eqRefl p')).eqTrans
          ((rem_mul_congr_both hpos_p' (.eqRefl _) h1_p).eqTrans
            (congrAp2 remF (Common.mul_one_right _) (.eqRefl p')))
      have hR : Δ1 ⊢[PRAAx] rem (((pw ζ' k * entry S' zero) * entry S' one) * v₀') p' ≐
          rem (pw ζ' (succ k) * entry S' zero) p' := by
        have hass : Δ1 ⊢[PRAAx] ((pw ζ' k * entry S' zero) * entry S' one) * v₀' ≐
            pw ζ' k * (entry S' one * v₀') * entry S' zero := by ipra_ring
        have hz_eq : Δ1 ⊢[PRAAx] rem (entry S' one * v₀') p' ≐ rem ζ' p' := by
          have hz_def : ζ' = rem (entry S' one * v₀') p' := by
            dsimp only [ζ', sh]
            rw [shift_rem_tm, shift_mul_tm, shift_entry_tm, shift_one_tm]
          rw [hz_def]
          exact (Division.rem_idempotent hpos_p').eqSymm
        refine (congrAp2 remF hass (.eqRefl p')).eqTrans ?_
        refine (rem_mul_congr_both hpos_p'
          (rem_mul_congr_both hpos_p' (.eqRefl _) hz_eq) (.eqRefl _)).eqTrans ?_
        exact congrAp2 remF (congrMul (pw_succ ζ' k).eqSymm (.eqRefl _)) (.eqRefl p')
      exact hL.eqSymm.eqTrans (hmul_v0.eqTrans hR)
  -- Step 4: At k = H, rem (pw ζ H) p ≐ one.
  have hH_inst := hpow.allE H
  simp only [Fm.subst_eq, subst_ap2, subst_entry, PTm.subst_mul, PTm.subst_zero,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at hH_inst
  have hremHH : Γ ⊢[PRAAx] rem H H ≐ zero := by
    have hm1 := rem_add_mul hpos_H one zero
    have he1 : Γ ⊢[PRAAx] H * one + zero ≐ H := (add_zero _).eqTrans (Common.mul_one_right H)
    exact (congrAp2 remF he1.eqSymm (.eqRefl H)).eqTrans (hm1.eqTrans (rem_zero H))
  have hS0_eq : Γ ⊢[PRAAx] rem (entry S zero) p ≐ rem (pw ζ H * entry S zero) p :=
    (congrAp2 remF (entry_congr (.eqRefl S) hremHH.eqSymm) (.eqRefl p)).eqTrans hH_inst
  have hzH : Γ ⊢[PRAAx] rem (pw ζ H) p ≐ one := by
    have hm := Foundations.ChineseRemainder.rem_mul_right_congr v₀ hpos_p hS0_eq
    have hv₀_rem : Γ ⊢[PRAAx] rem (entry S zero * v₀) p ≐ rem one p :=
      hv₀.eqTrans (Division.div_mod_of_lt hpos_p hp2).andE₂.eqSymm
    have hR : Γ ⊢[PRAAx] rem ((pw ζ H * entry S zero) * v₀) p ≐ rem (pw ζ H) p :=
      (congrAp2 remF (mul_assoc _ _ _) (.eqRefl p)).eqTrans
        ((rem_mul_congr_both hpos_p (.eqRefl _) hv₀_rem).eqTrans
          (congrAp2 remF (Common.mul_one_right _) (.eqRefl p)))
    exact hR.eqSymm.eqTrans (hm.eqSymm.eqTrans hv₀)
  -- Step 5: neg (rem ζ p ≐ one).
  have hζ_ne1 : Γ ⊢[PRAAx] neg (rem ζ p ≐ one) := by
    refine .impI ?_
    have hζ1 : ((rem ζ p ≐ one) :: Γ) ⊢[PRAAx] rem ζ p ≐ one := Prf.hyp0
    have hζ1_rem : ((rem ζ p ≐ one) :: Γ) ⊢[PRAAx] rem ζ p ≐ rem one p :=
      hζ1.eqTrans (Division.div_mod_of_lt hpos_p.wk hp2.wk).andE₂.eqSymm
    have hpow_w := hpow.wk (ψ := rem ζ p ≐ one)
    have hH2_w := hH2.wk (ψ := rem ζ p ≐ one)
    have hp_w := hp.wk (ψ := rem ζ p ≐ one)
    have hpos_p_w := hpos_p.wk (ψ := rem ζ p ≐ one)
    let constB : PTm 2 := entry (var 1) zero
    have hpt_sum : ((rem ζ p ≐ one) :: Γ) ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift H) ⟶
        rem (inst2 vecEntryBody (var 0) (Syn.shift S)) (Syn.shift p) ≐
        rem (inst2 constB (var 0) (Syn.shift S)) (Syn.shift p)) := by
      refine .allI (.impI ?_)
      ipra_scope i sh Δ2 shifting [p, H, S, ζ]
      have hi : Δ2 ⊢[PRAAx] lt i H' := Prf.hyp0
      have hH2_2 : Δ2 ⊢[PRAAx] le two H' := (shift_le_two hH2_w).wk
      have hp_2 : Δ2 ⊢[PRAAx] prime p' := (shift_prime_fm p ▸ hp_w.shift).wk
      have hpos_p_2 := Common.pos_of_one_le (le_trans Common.one_le_two hp_2.andE₁)
      have hζ1_2 : Δ2 ⊢[PRAAx] rem ζ' p' ≐ rem one p' := by
        have h := hζ1_rem.shift.wk (ψ := lt i H')
        simp only [shift_eq_fm, shift_rem_tm, shift_one_tm] at h
        exact h
      have hpos_H2 := Common.pos_of_one_le (le_trans Common.one_le_two hH2_2)
      have he1 : Δ2 ⊢[PRAAx] rem (entry S' i) p' ≐ rem (pw ζ' i * entry S' zero) p' := by
        have hrem_i : Δ2 ⊢[PRAAx] rem i H' ≐ i := (Division.div_mod_of_lt hpos_H2 hi).andE₂
        have hpow_i : Δ2 ⊢[PRAAx] rem (entry S' (rem i H')) p' ≐ rem (pw ζ' i * entry S' zero) p' :=
          hpow_w.allOpen.wk (ψ := lt i H')
        exact (congrAp2 remF (entry_congr (.eqRefl S') hrem_i.eqSymm) (.eqRefl p')).eqTrans hpow_i
      have hpow_z := rem_pow_congr hpos_p_2 hζ1_2 i
      have hmul_z : Δ2 ⊢[PRAAx] rem (pw ζ' i * entry S' zero) p' ≐ rem (entry S' zero) p' :=
        (rem_mul_congr_both hpos_p_2 hpow_z (.eqRefl _)).eqTrans
          (congrAp2 remF ((congrMul (pw_base_one i) (.eqRefl _)).eqTrans (one_mul _)) (.eqRefl p'))
      have hL : Δ2 ⊢[PRAAx] inst2 vecEntryBody i S' ≐ entry S' i := by
        rw [inst2_vecEntryBody]; exact .eqRefl _
      have hR : Δ2 ⊢[PRAAx] inst2 constB i S' ≐ entry S' zero := by
        simp only [inst2, constB, subst_entry, Syn.subst_var, Matrix.cons_val_one, PTm.subst_zero]
        exact .eqRefl _
      exact (congrAp2 remF hL (.eqRefl p')).eqTrans
        (he1.eqTrans (hmul_z.eqTrans (congrAp2 remF hR.eqSymm (.eqRefl p'))))
    have hsum_mod := sum_congr_mod vecEntryBody constB hpos_p_w hpt_sum
    have hconst_sum : ((rem ζ p ≐ one) :: Γ) ⊢[PRAAx] ap2 (sumF constB) H S ≐ H * entry S zero := by
      refine sum_const_eq constB H S (entry S zero) (.allI (.impI ?_))
      simp only [inst2, constB, subst_entry, Syn.subst_var, Matrix.cons_val_one, PTm.subst_zero, Syn.shift]
      exact .eqRefl _
    have hsum_zero : ((rem ζ p ≐ one) :: Γ) ⊢[PRAAx] dvd p (H * entry S zero) :=
      (congrAp2 remF hconst_sum (.eqRefl p)).eqSymm.eqTrans (hsum_mod.eqSymm.eqTrans hsum.wk)
    exact .orE (euclid_lemma_at hp_w hsum_zero) (ndpH.wk.wk.impE Prf.hyp0) (hS0.wk.wk.impE Prf.hyp0)
  -- Step 6: p ∤ ζ, so ζ^(p-1) ≡ 1 (mod p); invert (p-1) mod H to get ζ ≡ 1 (mod p).
  have hζ_nz : Γ ⊢[PRAAx] neg (dvd p ζ) := by
    refine .impI ?_
    have hζ0 : (dvd p ζ :: Γ) ⊢[PRAAx] rem ζ p ≐ rem zero p :=
      Prf.hyp0.eqTrans (rem_zero p).eqSymm
    have hpow_z : (dvd p ζ :: Γ) ⊢[PRAAx] pw ζ H ≐ pw ζ (pred H) * ζ :=
      (congrPw (.eqRefl ζ) hpos_H.wk).eqTrans (pw_succ ζ (pred H))
    have hzH0 : (dvd p ζ :: Γ) ⊢[PRAAx] rem (pw ζ H) p ≐ zero :=
      (congrAp2 remF hpow_z (.eqRefl p)).eqTrans
        ((rem_mul_congr_both hpos_p.wk (.eqRefl _) hζ0).eqTrans
          ((congrAp2 remF (mul_zero _) (.eqRefl p)).eqTrans (rem_zero p)))
    exact succ_ne_zero (hzH.wk.eqSymm.eqTrans hzH0)
  let c := pw (pred p) (pred (pred H))
  have hrc : Γ ⊢[PRAAx] rem (pred p * c) H ≐ one := mul_invMod_self hH ndHp
  have hdivc := (div_mod_at (x := pred p * c) hpos_H).andE₁
  have hsplit : Γ ⊢[PRAAx] pred p * c ≐ H * quo (pred p * c) H + one :=
    hdivc.eqTrans (congrAdd (.eqRefl _) hrc)
  have hzH_rem : Γ ⊢[PRAAx] rem (pw ζ H) p ≐ rem one p :=
    hzH.eqTrans (Division.div_mod_of_lt hpos_p hp2).andE₂.eqSymm
  have hlhs : Γ ⊢[PRAAx] rem (pw ζ (pred p * c)) p ≐ rem one p :=
    (congrAp2 remF (pw_pow ζ (pred p) c).eqSymm (.eqRefl p)).eqTrans
      ((rem_pow_congr hpos_p (fermat_unit_at hp hζ_nz) c).eqTrans
        (congrAp2 remF (pw_base_one c) (.eqRefl p)))
  have hrhs : Γ ⊢[PRAAx] rem (pw ζ (pred p * c)) p ≐ rem ζ p := by
    have hpows : Γ ⊢[PRAAx] pw ζ (pred p * c) ≐ pw (pw ζ H) (quo (pred p * c) H) * ζ :=
      (congrPw (.eqRefl ζ) hsplit).eqTrans
        ((pw_add ζ _ one).eqTrans
          (congrMul (pw_pow ζ H _).eqSymm (pw_one ζ)))
    have hpow1 : Γ ⊢[PRAAx] rem (pw (pw ζ H) (quo (pred p * c) H)) p ≐ rem one p :=
      (rem_pow_congr hpos_p hzH_rem _).eqTrans
        (congrAp2 remF (pw_base_one _) (.eqRefl p))
    exact (congrAp2 remF hpows (.eqRefl p)).eqTrans
      ((rem_mul_congr_both hpos_p hpow1 (.eqRefl _)).eqTrans
        (congrAp2 remF (one_mul ζ) (.eqRefl p)))
  exact hζ_ne1.impE (hrhs.eqSymm.eqTrans (hlhs.eqTrans (Division.div_mod_of_lt hpos_p hp2).andE₂))

end CyclicVanishingMinorObstruction

/-! ## Section 2: Single-Row `ℤ/p`-Linear Functional Rank-1 Obstruction -/

section SingleRowLinearFunctionalObstruction

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

omit [Coefficients] in
private theorem shift_pw_tm (b e : PTm n) :
    Syn.shift (pw b e) = pw (Syn.shift b) (Syn.shift e) := by
  simp only [Syn.shift, pw, subst_ap2]

private def cyclicFuncArgs (p F R S A₀ Z y : PTm n) : PTm n :=
  pairT (pairT (pairT p F) (pairT R S)) (pairT (pairT A₀ Z) y)
omit [Coefficients] in
ipra_subst cyclicFuncArgs

private def cyclicFuncBody (f : PTm 2) : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := fstT (sndT (var 1))
  inst2 f
    (coeffMul (fstT a) (sndT a) (fstT b) (sndT b) (fstT c)
      (coeffPower (fstT a) (sndT a) (fstT b) (sndT b) (sndT c) (var 0)))
    (sndT (sndT (var 1)))

private def cyclicFuncSeq (f : PTm 2) (p F R S H A₀ Z y : PTm n) : PTm n :=
  sequence (cyclicFuncBody f) H (cyclicFuncArgs p F R S A₀ Z y)
omit [Coefficients] in
ipra_subst cyclicFuncSeq [subst_sequence, subst_cyclicFuncArgs]

omit [Coefficients] in
private theorem congrFst {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] fstT a ≐ fstT b := by ipra_rw [h] using [subst_fstT]

omit [Coefficients] in
private theorem congrSnd {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] sndT a ≐ sndT b := by ipra_rw [h] using [subst_sndT]

private theorem cyclic_func_at (f : PTm 2) (p F R S H A₀ Z y i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i H) :
    Γ ⊢[PRAAx] entry (cyclicFuncSeq f p F R S H A₀ Z y) i ≐
      inst2 f (coeffMul p F R S A₀ (coeffPower p F R S Z i)) y := by
  refine (sequence_decode (cyclicFuncBody f) hi).eqTrans ?_
  have hl : inst2 (cyclicFuncBody f) i (cyclicFuncArgs p F R S A₀ Z y) =
      inst2 f
        (coeffMul (fstT (fstT (fstT (cyclicFuncArgs p F R S A₀ Z y))))
          (sndT (fstT (fstT (cyclicFuncArgs p F R S A₀ Z y))))
          (fstT (sndT (fstT (cyclicFuncArgs p F R S A₀ Z y))))
          (sndT (sndT (fstT (cyclicFuncArgs p F R S A₀ Z y))))
          (fstT (fstT (sndT (cyclicFuncArgs p F R S A₀ Z y))))
          (coeffPower (fstT (fstT (fstT (cyclicFuncArgs p F R S A₀ Z y))))
            (sndT (fstT (fstT (cyclicFuncArgs p F R S A₀ Z y))))
            (fstT (sndT (fstT (cyclicFuncArgs p F R S A₀ Z y))))
            (sndT (sndT (fstT (cyclicFuncArgs p F R S A₀ Z y))))
            (sndT (fstT (sndT (cyclicFuncArgs p F R S A₀ Z y)))) i))
        (sndT (sndT (cyclicFuncArgs p F R S A₀ Z y))) := by
    rw [inst2]
    simp only [cyclicFuncBody, subst_inst2, subst_coeffMul, subst_coeffPower, subst_fstT,
      subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hl]
  let x := cyclicFuncArgs p F R S A₀ Z y
  have ha : Γ ⊢[PRAAx] fstT (fstT x) ≐ pairT p F :=
    (congrFst (fst_pair _ _)).eqTrans (fst_pair _ _)
  have hb : Γ ⊢[PRAAx] sndT (fstT x) ≐ pairT R S :=
    (congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _)
  have hc : Γ ⊢[PRAAx] fstT (sndT x) ≐ pairT A₀ Z :=
    (congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)
  have hy : Γ ⊢[PRAAx] sndT (sndT x) ≐ y :=
    (congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)
  have hp_eq : Γ ⊢[PRAAx] fstT (fstT (fstT x)) ≐ p := (congrFst ha).eqTrans (fst_pair _ _)
  have hF_eq : Γ ⊢[PRAAx] sndT (fstT (fstT x)) ≐ F := (congrSnd ha).eqTrans (snd_pair _ _)
  have hR_eq : Γ ⊢[PRAAx] fstT (sndT (fstT x)) ≐ R := (congrFst hb).eqTrans (fst_pair _ _)
  have hS_eq : Γ ⊢[PRAAx] sndT (sndT (fstT x)) ≐ S := (congrSnd hb).eqTrans (snd_pair _ _)
  have hA_eq : Γ ⊢[PRAAx] fstT (fstT (sndT x)) ≐ A₀ := (congrFst hc).eqTrans (fst_pair _ _)
  have hZ_eq : Γ ⊢[PRAAx] sndT (fstT (sndT x)) ≐ Z := (congrSnd hc).eqTrans (snd_pair _ _)
  have hpow : Γ ⊢[PRAAx]
      coeffPower (fstT (fstT (fstT x))) (sndT (fstT (fstT x)))
        (fstT (sndT (fstT x))) (sndT (sndT (fstT x))) (sndT (fstT (sndT x))) i ≐
      coeffPower p F R S Z i := by
    ipra_congr (coeffPower (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
      with [hp_eq, hF_eq, hR_eq, hS_eq, hZ_eq, .eqRefl i]
  have hmul : Γ ⊢[PRAAx]
      coeffMul (fstT (fstT (fstT x))) (sndT (fstT (fstT x)))
        (fstT (sndT (fstT x))) (sndT (sndT (fstT x))) (fstT (fstT (sndT x)))
        (coeffPower (fstT (fstT (fstT x))) (sndT (fstT (fstT x)))
          (fstT (sndT (fstT x))) (sndT (sndT (fstT x))) (sndT (fstT (sndT x))) i) ≐
      coeffMul p F R S A₀ (coeffPower p F R S Z i) := by
    ipra_congr (coeffMul (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
      with [hp_eq, hF_eq, hR_eq, hS_eq, hA_eq, hpow]
  exact congrInst2 f hmul hy

private def mulGeomArgs (p F R S A₀ Z : PTm n) : PTm n :=
  pairT (pairT (pairT p F) (pairT R S)) (pairT A₀ (geomArgs p F R S Z))
omit [Coefficients] in
ipra_subst mulGeomArgs [subst_geomArgs]

private def mulGeomBody : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := sndT (var 1)
  coeffMul (fstT a) (sndT a) (fstT b) (sndT b) (fstT c)
    (inst2 geomBody (var 0) (sndT c))

private theorem mul_geom_at (p F R S A₀ Z i : PTm n) :
    Γ ⊢[PRAAx] inst2 mulGeomBody i (mulGeomArgs p F R S A₀ Z) ≐
      coeffMul p F R S A₀ (inst2 geomBody i (geomArgs p F R S Z)) := by
  have hl : inst2 mulGeomBody i (mulGeomArgs p F R S A₀ Z) =
      coeffMul (fstT (fstT (fstT (mulGeomArgs p F R S A₀ Z))))
        (sndT (fstT (fstT (mulGeomArgs p F R S A₀ Z))))
        (fstT (sndT (fstT (mulGeomArgs p F R S A₀ Z))))
        (sndT (sndT (fstT (mulGeomArgs p F R S A₀ Z))))
        (fstT (sndT (mulGeomArgs p F R S A₀ Z)))
        (inst2 geomBody i (sndT (sndT (mulGeomArgs p F R S A₀ Z)))) := by
    rw [inst2]
    simp only [mulGeomBody, subst_coeffMul, subst_fstT, subst_sndT, subst_inst2,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hl]
  let x := mulGeomArgs p F R S A₀ Z
  have ha : Γ ⊢[PRAAx] fstT (fstT x) ≐ pairT p F :=
    (congrFst (fst_pair _ _)).eqTrans (fst_pair _ _)
  have hb : Γ ⊢[PRAAx] sndT (fstT x) ≐ pairT R S :=
    (congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _)
  have hc : Γ ⊢[PRAAx] sndT x ≐ pairT A₀ (geomArgs p F R S Z) := snd_pair _ _
  have hp_eq : Γ ⊢[PRAAx] fstT (fstT (fstT x)) ≐ p := (congrFst ha).eqTrans (fst_pair _ _)
  have hF_eq : Γ ⊢[PRAAx] sndT (fstT (fstT x)) ≐ F := (congrSnd ha).eqTrans (snd_pair _ _)
  have hR_eq : Γ ⊢[PRAAx] fstT (sndT (fstT x)) ≐ R := (congrFst hb).eqTrans (fst_pair _ _)
  have hS_eq : Γ ⊢[PRAAx] sndT (sndT (fstT x)) ≐ S := (congrSnd hb).eqTrans (snd_pair _ _)
  have hA_eq : Γ ⊢[PRAAx] fstT (sndT x) ≐ A₀ := (congrFst hc).eqTrans (fst_pair _ _)
  have hg_eq : Γ ⊢[PRAAx] inst2 geomBody i (sndT (sndT x)) ≐
      inst2 geomBody i (geomArgs p F R S Z) :=
    congrInst2 geomBody (.eqRefl i) ((congrSnd hc).eqTrans (snd_pair _ _))
  ipra_congr (coeffMul (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [hp_eq, hF_eq, hR_eq, hS_eq, hA_eq, hg_eq]

private def funcCompBody (f g : PTm 2) : PTm 2 :=
  inst2 f (inst2 g (var 0) (fstT (var 1))) (sndT (var 1))

omit [Coefficients] in
private theorem inst2_funcCompBody (f g : PTm 2) (i x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (funcCompBody f g) i (pairT x y) ≐ inst2 f (inst2 g i x) y := by
  have hl : inst2 (funcCompBody f g) i (pairT x y) =
      inst2 f (inst2 g i (fstT (pairT x y))) (sndT (pairT x y)) := by
    rw [inst2]
    simp only [funcCompBody, subst_inst2, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hl]
  exact congrInst2 f (congrInst2 g (.eqRefl i) (fst_pair x y)) (snd_pair x y)

private theorem shift_linearFunctionalModP (f : PTm 2) (p F y : PTm n) :
    (linearFunctionalModP f p F y).shift =
      linearFunctionalModP f (Syn.shift p) (Syn.shift F) (Syn.shift y) := by
  simp only [Fm.shift, subst_linearFunctionalModP]; rfl

omit [Coefficients] in
private theorem shift_geomArgs (p F R S A : PTm n) :
    Syn.shift (geomArgs p F R S A) =
      geomArgs (Syn.shift p) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift A) := by
  simp only [Syn.shift, subst_geomArgs]

/-- Any separated power `Z` of order `H ≥ 2` has vanishing geometric sum `∑_{i<H} Z^i = 0`. -/
theorem geom_sum_zero_of_separated [ModularCoefficients] (p F R S Z H : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hH : Γ ⊢[PRAAx] le two H) (hsep : Γ ⊢[PRAAx] separatedPowers p F R S Z H) :
    Γ ⊢[PRAAx] coeffSum geomBody p F H (geomArgs p F R S Z) ≐ coeffZero p F := by
  have hH1 := le_trans Common.one_le_two hH
  have hpos_H := Common.pos_of_one_le hH1
  have hrem1 : Γ ⊢[PRAAx] rem one H ≐ one := (Division.div_mod_of_lt hpos_H hH).andE₂
  have hne1 : Γ ⊢[PRAAx] neg (rem one H ≐ zero) :=
    .impI (succ_ne_zero (hrem1.wk.eqSymm.eqTrans Prf.hyp0))
  have hsep1 := separated_power p F R S Z H one hp hF hR hH1 hsep hne1
  have hperiod : Γ ⊢[PRAAx] coeffPower p F R S (coeffPower p F R S Z one) H ≐ coeffUnit p F R S :=
    hsep1.andE₁
  refine Prf.exE hsep1.andE₂ ?_
  let D : PTm (n + 1) := var 0
  let p' : PTm (n + 1) := Syn.shift p
  let F' : PTm (n + 1) := Syn.shift F
  let R' : PTm (n + 1) := Syn.shift R
  let S' : PTm (n + 1) := Syn.shift S
  let Z' : PTm (n + 1) := Syn.shift Z
  let H' : PTm (n + 1) := Syn.shift H
  let A_sh : PTm (n + 1) := Syn.shift (coeffPower p F R S Z one)
  have hA_eq : A_sh = coeffPower p' F' R' S' Z' one := by
    dsimp only [A_sh, p', F', R', S', Z']
    simp only [Syn.shift, subst_coeffPower, PTm.subst_succ, PTm.subst_zero]
  let Δ := (D ≐ coeffAdd p' F' (coeffUnit p' F' R' S') (coeffMul p' F' R' S' A_sh D)) ::
    Γ.map Fm.shift
  have hsepD : Δ ⊢[PRAAx] D ≐ coeffAdd p' F' (coeffUnit p' F' R' S')
      (coeffMul p' F' R' S' (coeffPower p' F' R' S' Z' one) D) := by
    rw [← hA_eq]
    exact Prf.hyp0
  have hp' : Δ ⊢[PRAAx] le two p' := (shift_le_two hp).wk
  have hF' : Δ ⊢[PRAAx] le one F' := (shift_le_one hF).wk
  have hR' : Δ ⊢[PRAAx] lt R' (pw p' F') := by
    have h := hR.shift.wk (ψ := D ≐ coeffAdd p' F' (coeffUnit p' F' R' S') (coeffMul p' F' R' S' A_sh D))
    rw [shift_lt_fm, shift_pw_tm] at h
    exact h
  have hperiod' : Δ ⊢[PRAAx] coeffPower p' F' R' S' (coeffPower p' F' R' S' Z' one) H' ≐
      coeffUnit p' F' R' S' := by
    have h := hperiod.shift.wk (ψ := D ≐ coeffAdd p' F' (coeffUnit p' F' R' S') (coeffMul p' F' R' S' A_sh D))
    simp only [Fm.shift, Fm.subst_eq, subst_coeffPower, subst_coeffUnit, PTm.subst_succ, PTm.subst_zero] at h
    exact h
  have hgeom := Algebra.FiniteSeries.geom_sum_zero p' F' R' S' (coeffPower p' F' R' S' Z' one)
    D H' hp' hF' hR' hperiod' hsepD
  have hswap : Δ ⊢[PRAAx] coeffSum geomBody p' F' H' (geomArgs p' F' R' S' Z') ≐
      coeffSum geomBody p' F' H' (geomArgs p' F' R' S' (coeffPower p' F' R' S' Z' one)) := by
    refine fold_congr geomBody geomBody p' F' H' (geomArgs p' F' R' S' Z')
      (geomArgs p' F' R' S' (coeffPower p' F' R' S' Z' one)) (.allI (.impI ?_))
    ipra_scope j sh2 Δ2 shifting [p', F', R', S', Z']
    have hp'' : Δ2 ⊢[PRAAx] le two p'' := (shift_le_two hp').wk
    have hF'' : Δ2 ⊢[PRAAx] le one F'' := (shift_le_one hF').wk
    have hR'' : Δ2 ⊢[PRAAx] lt R'' (pw p'' F'') := by
      have h := hR'.shift.wk (ψ := lt j (Syn.shift H'))
      rw [shift_lt_fm, shift_pw_tm] at h
      exact h
    have hA'' : Syn.shift (coeffPower p' F' R' S' Z' one) = coeffPower p'' F'' R'' S'' Z'' one := by
      simp only [Syn.shift, subst_coeffPower, PTm.subst_succ, PTm.subst_zero]; rfl
    rw [shift_geomArgs, shift_geomArgs, hA'']
    refine (geom_at p'' F'' R'' S'' Z'' j).eqTrans ?_
    refine (coeff_power_congr p'' F'' R'' S'' (.eqRefl Z'') (one_mul j).eqSymm).eqTrans ?_
    refine (coeff_power_mul p'' F'' R'' S'' Z'' one j hp'' hF'' hR'').eqTrans ?_
    exact (geom_at p'' F'' R'' S'' (coeffPower p'' F'' R'' S'' Z'' one) j).eqSymm
  have hgoal := hswap.eqTrans hgeom
  simp only [Fm.shift, Fm.subst_eq, subst_coeffSum, subst_coeffZero, subst_geomArgs]
  exact hgoal

/-- Commuting any `ℤ/p`-linear functional `f` with a finite `coeffSum` modulo `p`. -/
theorem linear_functional_sum_mod_p (f g : PTm 2) (p F N x y : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hlin : Γ ⊢[PRAAx] linearFunctionalModP f p F y) :
    Γ ⊢[PRAAx] rem (inst2 f (coeffSum g p F N x) y) p ≐
      rem (ap2 (sumF (funcCompBody f g)) N (pairT x y)) p := by
  have hall : Γ ⊢[PRAAx] Fm.all (
      rem (inst2 f (coeffSum g (Syn.shift p) (Syn.shift F) (var 0) (Syn.shift x)) (Syn.shift y)) (Syn.shift p) ≐
      rem (ap2 (sumF (funcCompBody f g)) (var 0) (pairT (Syn.shift x) (Syn.shift y))) (Syn.shift p)) := by
    refine PRA.qfInd _ trivial ?_ ?_
    · simp only [Fm.subst_eq, subst_ap2, subst_coeffSum, subst_inst2, subst_pairT,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      have hL : Γ ⊢[PRAAx] inst2 f (coeffSum g p F zero x) y ≐ zero :=
        (congrInst2 f (coeff_sum_zero g p F x) (.eqRefl y)).eqTrans hlin.andE₁
      exact (congrAp2 remF hL (.eqRefl p)).eqTrans
        (congrAp2 remF (sum_zero (funcCompBody f g) (pairT x y)).eqSymm (.eqRefl p))
    · ipra_ind_simp [subst_ap2, subst_coeffSum, subst_inst2, subst_pairT, PTm.subst_succ,
        Syn.subst_repl_shift]
      ipra_scope k sh Δ1 shifting [p, F, x, y]
      have hp' : Δ1 ⊢[PRAAx] le one p' := (shift_le_one hp).wk
      have hpos_p' := Common.pos_of_one_le hp'
      have hlin' : Δ1 ⊢[PRAAx] linearFunctionalModP f p' F' y' :=
        (shift_linearFunctionalModP f p F y ▸ hlin.shift).wk
      have hadd := (hlin'.andE₂.andE₁.allE (coeffSum g p' F' k x')).allE (inst2 g k x')
      simp only [Fm.subst_eq, subst_ap2, subst_inst2, subst_coeffAdd, PTm.subst_add,
        Syn.subst_var, fin1_eq, up_zero, up_succ, Syn.inst_zero, Syn.subst_inst_shift,
        Syn.subst_up_shift] at hadd
      have hL : Δ1 ⊢[PRAAx] rem (inst2 f (coeffSum g p' F' (succ k) x') y') p' ≐
          rem (inst2 f (coeffSum g p' F' k x') y' + inst2 f (inst2 g k x') y') p' :=
        (congrAp2 remF (congrInst2 f (coeff_sum_succ g p' F' k x') (.eqRefl y')) (.eqRefl p')).eqTrans hadd
      have hR : Δ1 ⊢[PRAAx] rem (ap2 (sumF (funcCompBody f g)) (succ k) (pairT x' y')) p' ≐
          rem (ap2 (sumF (funcCompBody f g)) k (pairT x' y') + inst2 f (inst2 g k x') y') p' :=
        congrAp2 remF ((sum_succ' (funcCompBody f g) k (pairT x' y')).eqTrans
          (congrAdd (.eqRefl _) (inst2_funcCompBody f g k x' y'))) (.eqRefl p')
      exact hL.eqTrans ((rem_add_congr hpos_p' Prf.hyp0 (.eqRefl _)).eqTrans hR.eqSymm)
  have hinst := hall.allE N
  simp only [Fm.subst_eq, subst_ap2, subst_coeffSum, subst_inst2, subst_pairT,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at hinst
  exact hinst

/-- Over primes `p, H` with `p ∤ H` and `H ∤ (p - 1)`, a `ℤ/p`-linear functional `f` applied
along a single cyclic row `i ↦ A₀ · Z^i` (`Z` `H`-separated) cannot satisfy all shifted
2×2 minor congruences modulo `p` as soon as at least one index `r₀ < H` is nonzero modulo `p`. -/
theorem single_row_functional_minors_nonzero [ModularCoefficients]
    (f : PTm 2) (p F R S Z H A₀ y r₀ : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hH : Γ ⊢[PRAAx] prime H)
    (ndpH : Γ ⊢[PRAAx] neg (dvd p H)) (ndHp : Γ ⊢[PRAAx] neg (dvd H (pred p)))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hsep : Γ ⊢[PRAAx] separatedPowers p F R S Z H)
    (hlin : Γ ⊢[PRAAx] linearFunctionalModP f p F y)
    (hr₀ : Γ ⊢[PRAAx] lt r₀ H)
    (hnz : Γ ⊢[PRAAx] neg (dvd p (inst2 f (coeffMul p F R S A₀ (coeffPower p F R S Z r₀)) y))) :
    Γ ⊢[PRAAx] neg (cyclicMinorsModP p H (cyclicFuncSeq f p F R S H A₀ Z y)) := by
  have hp2 := hp.andE₁
  have hp1 := le_trans Common.one_le_two hp2
  have hpos_p := Common.pos_of_one_le hp1
  have hH2 := hH.andE₁
  let Sseq := cyclicFuncSeq f p F R S H A₀ Z y
  let mArgs := mulGeomArgs p F R S A₀ Z
  have hfold : Γ ⊢[PRAAx] coeffMul p F R S A₀ (coeffSum geomBody p F H (geomArgs p F R S Z)) ≐
      coeffSum mulGeomBody p F H mArgs := by
    refine fold_product geomBody mulGeomBody p F R S A₀ H (geomArgs p F R S Z) mArgs hp1 (.allI (.impI ?_))
    ipra_scope i sh Δ1 shifting [p, F, R, S, A₀, Z]
    have h1 : Δ1 ⊢[PRAAx] coeffMul p' F' R' S' A₀' (inst2 geomBody i (geomArgs p' F' R' S' Z')) ≐
        inst2 mulGeomBody i (mulGeomArgs p' F' R' S' A₀' Z') :=
      (mul_geom_at p' F' R' S' A₀' Z' i).eqSymm
    dsimp only [mulGeomArgs, mArgs, sh] at h1 ⊢
    rw [show Syn.shift (pairT (pairT (pairT p F) (pairT R S)) (pairT A₀ (geomArgs p F R S Z))) =
        pairT (pairT (pairT p' F') (pairT R' S')) (pairT A₀' (geomArgs p' F' R' S' Z')) by
          simp only [shift_pair_tm, shift_geomArgs]; rfl,
        shift_geomArgs]
    exact h1
  have hgeom0 := geom_sum_zero_of_separated p F R S Z H hp2 hF hR hH2 hsep
  have hprod0 : Γ ⊢[PRAAx] coeffSum mulGeomBody p F H mArgs ≐ coeffZero p F :=
    hfold.eqSymm.eqTrans ((mul_pair_congr p F R S (.eqRefl A₀) hgeom0).eqTrans (empty_product p F R S A₀))
  have hf_zero : Γ ⊢[PRAAx] rem (inst2 f (coeffSum mulGeomBody p F H mArgs) y) p ≐ zero :=
    (congrAp2 remF ((congrInst2 f hprod0 (.eqRefl y)).eqTrans hlin.andE₁) (.eqRefl p)).eqTrans (rem_zero p)
  have hpt_sum : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift H) ⟶
      rem (inst2 vecEntryBody (var 0) (Syn.shift Sseq)) (Syn.shift p) ≐
      rem (inst2 (funcCompBody f mulGeomBody) (var 0) (Syn.shift (pairT mArgs y))) (Syn.shift p)) := by
    refine .allI (.impI ?_)
    ipra_scope i sh Δ1 shifting [p, F, R, S, Z, H, A₀, y, Sseq, mArgs]
    have hi : Δ1 ⊢[PRAAx] lt i H' := Prf.hyp0
    have hL : Δ1 ⊢[PRAAx] inst2 vecEntryBody i Sseq' ≐
        inst2 f (coeffMul p' F' R' S' A₀' (coeffPower p' F' R' S' Z' i)) y' := by
      rw [inst2_vecEntryBody]
      have hS_eq : Sseq' = cyclicFuncSeq f p' F' R' S' H' A₀' Z' y' := by
        dsimp only [Sseq', Sseq, sh]; rw [Syn.shift]; simp only [subst_cyclicFuncSeq]; rfl
      rw [hS_eq]
      exact cyclic_func_at f p' F' R' S' H' A₀' Z' y' i hi
    have hR : Δ1 ⊢[PRAAx] inst2 (funcCompBody f mulGeomBody) i (Syn.shift (pairT mArgs y)) ≐
        inst2 f (coeffMul p' F' R' S' A₀' (coeffPower p' F' R' S' Z' i)) y' := by
      rw [show Syn.shift (pairT mArgs y) = pairT mArgs' y' by rw [shift_pair_tm]]
      refine (inst2_funcCompBody f mulGeomBody i mArgs' y').eqTrans ?_
      have hm_eq : mArgs' = mulGeomArgs p' F' R' S' A₀' Z' := by
        dsimp only [mArgs', mArgs, sh]; rw [Syn.shift]; simp only [subst_mulGeomArgs]; rfl
      rw [hm_eq]
      exact congrInst2 f ((mul_geom_at p' F' R' S' A₀' Z' i).eqTrans
        (mul_pair_congr p' F' R' S' (.eqRefl A₀') (geom_at p' F' R' S' Z' i))) (.eqRefl y')
    exact congrAp2 remF (hL.eqTrans hR.eqSymm) (.eqRefl p')
  have hsum : Γ ⊢[PRAAx] dvd p (ap2 (sumF vecEntryBody) H Sseq) :=
    (sum_congr_mod vecEntryBody (funcCompBody f mulGeomBody) hpos_p hpt_sum).eqTrans
      ((linear_functional_sum_mod_p f mulGeomBody p F H mArgs y hp1 hlin).eqSymm.eqTrans hf_zero)
  have hSr₀ : Γ ⊢[PRAAx] neg (dvd p (entry Sseq r₀)) :=
    .impI (hnz.wk.impE ((congrAp2 remF (cyclic_func_at f p F R S H A₀ Z y r₀ hr₀).eqSymm.wk (.eqRefl p)).eqTrans Prf.hyp0))
  exact .impI (cyclic_rank_one_contradiction p H Sseq r₀ hp.wk hH.wk ndpH.wk ndHp.wk hsum.wk Prf.hyp0 hr₀.wk hSr₀.wk)

/-- Rank-1 scalar outer-product relation modulo `p` for a single cyclic row under a functional `f`. -/
def outerRowModP (f : PTm 2) (p F R S Z H A₀ y w aSeq bSeq : PTm n) : Fm PTm n :=
  Fm.all (le one (var 0) ⟶ lt (var 0) (Syn.shift H) ⟶
    Fm.all (le one (var 0) ⟶ lt (var 0) (Syn.shift (Syn.shift H)) ⟶
      rem (inst2 f (coeffMul (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift F))
          (Syn.shift (Syn.shift R)) (Syn.shift (Syn.shift S)) (Syn.shift (Syn.shift A₀))
          (coeffPower (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift F))
            (Syn.shift (Syn.shift R)) (Syn.shift (Syn.shift S)) (Syn.shift (Syn.shift Z))
            (rem (var 1 + var 0) (Syn.shift (Syn.shift H)))))
        (Syn.shift (Syn.shift y))) (Syn.shift (Syn.shift p)) ≐
      rem (Syn.shift (Syn.shift w) * entry (Syn.shift (Syn.shift aSeq)) (var 1) *
          entry (Syn.shift (Syn.shift bSeq)) (var 0)) (Syn.shift (Syn.shift p))))
omit [Coefficients] in
ipra_subst outerRowModP [subst_le, subst_lt, subst_ap2, subst_inst2, subst_coeffMul, subst_coeffPower,
  subst_entry, PTm.subst_add, PTm.subst_mul, PTm.subst_succ, PTm.subst_zero, Syn.subst_shift, Syn.shift_subst]

private theorem shift_outerRowModP (f : PTm 2) (p F R S Z H A₀ y w aSeq bSeq : PTm n) :
    (outerRowModP f p F R S Z H A₀ y w aSeq bSeq).shift =
      outerRowModP f (Syn.shift p) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift Z)
        (Syn.shift H) (Syn.shift A₀) (Syn.shift y) (Syn.shift w) (Syn.shift aSeq) (Syn.shift bSeq) := by
  simp only [Fm.shift, subst_outerRowModP]; rfl

private theorem outer_pair_at
    (f : PTm 2) (p F R S Z H A₀ y w aSeq bSeq x₁ y₁ : PTm n)
    (houter : Γ ⊢[PRAAx] outerRowModP f p F R S Z H A₀ y w aSeq bSeq)
    (hx₁ : Γ ⊢[PRAAx] le one x₁) (hxH : Γ ⊢[PRAAx] lt x₁ H)
    (hy₁ : Γ ⊢[PRAAx] le one y₁) (hyH : Γ ⊢[PRAAx] lt y₁ H)
    (hH1 : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] rem (entry (cyclicFuncSeq f p F R S H A₀ Z y) (rem (x₁ + y₁) H)) p ≐
      rem (w * entry aSeq x₁ * entry bSeq y₁) p := by
  unfold outerRowModP at houter
  have h1 := houter.allE x₁
  simp only [Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_le, subst_lt, subst_ap2,
    subst_inst2, subst_coeffMul, subst_coeffPower, subst_entry, PTm.subst_add, PTm.subst_mul,
    PTm.subst_succ, PTm.subst_zero, Syn.subst_var, fin1_eq, up_zero, up_succ,
    Syn.inst_zero, Syn.subst_inst_shift, Syn.subst_up_shift] at h1
  have h2 := ((h1.impE hx₁).impE hxH).allE y₁
  simp only [Fm.subst_imp, Fm.subst_eq, subst_le, subst_lt, subst_ap2,
    subst_inst2, subst_coeffMul, subst_coeffPower, subst_entry, PTm.subst_add, PTm.subst_mul,
    PTm.subst_succ, PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at h2
  have h3 := (h2.impE hy₁).impE hyH
  have hrem_lt : Γ ⊢[PRAAx] lt (rem (x₁ + y₁) H) H :=
    (div_mod_at (Common.pos_of_one_le hH1)).andE₂
  exact (congrAp2 remF (cyclic_func_at f p F R S H A₀ Z y (rem (x₁ + y₁) H) hrem_lt) (.eqRefl p)).eqTrans h3

/-- Under the same hypotheses as `single_row_functional_minors_nonzero`, a single cyclic row
under a `ℤ/p`-linear functional `f` cannot equal any scalar rank-1 outer product
`w · aSeq[x] · bSeq[y] (mod p)` on `1 ≤ x, y < H`. -/
theorem single_row_functional_not_rank_one [ModularCoefficients]
    (f : PTm 2) (p F R S Z H A₀ y r₀ w aSeq bSeq : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hH : Γ ⊢[PRAAx] prime H)
    (ndpH : Γ ⊢[PRAAx] neg (dvd p H)) (ndHp : Γ ⊢[PRAAx] neg (dvd H (pred p)))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hsep : Γ ⊢[PRAAx] separatedPowers p F R S Z H)
    (hlin : Γ ⊢[PRAAx] linearFunctionalModP f p F y)
    (hr₀ : Γ ⊢[PRAAx] lt r₀ H)
    (hnz : Γ ⊢[PRAAx] neg (dvd p (inst2 f (coeffMul p F R S A₀ (coeffPower p F R S Z r₀)) y))) :
    Γ ⊢[PRAAx] neg (outerRowModP f p F R S Z H A₀ y w aSeq bSeq) := by
  refine .impI ?_
  have hnmin := (single_row_functional_minors_nonzero f p F R S Z H A₀ y r₀ hp hH ndpH ndHp hF hR hsep hlin hr₀ hnz).wk
    (ψ := outerRowModP f p F R S Z H A₀ y w aSeq bSeq)
  have houter0 : (outerRowModP f p F R S Z H A₀ y w aSeq bSeq :: Γ) ⊢[PRAAx]
      outerRowModP f p F R S Z H A₀ y w aSeq bSeq := Prf.hyp0
  have hp1_0 : (outerRowModP f p F R S Z H A₀ y w aSeq bSeq :: Γ) ⊢[PRAAx] le one p :=
    (le_trans Common.one_le_two hp.andE₁).wk
  have hH1_0 : (outerRowModP f p F R S Z H A₀ y w aSeq bSeq :: Γ) ⊢[PRAAx] le one H :=
    (le_trans Common.one_le_two hH.andE₁).wk
  refine hnmin.impE (.allI (.impI (.impI ?_)))
  ipra_scope x₁ sh1 Δ1 shifting [p, F, R, S, Z, H, A₀, y, w, aSeq, bSeq]
  have hx₁₁ : Δ1 ⊢[PRAAx] le one x₁ := Prf.hyp1
  have hx₁H : Δ1 ⊢[PRAAx] lt x₁ H' := Prf.hyp0
  have hp1_1 : Δ1 ⊢[PRAAx] le one p' := ((shift_le_one hp1_0).wk).wk
  have hH1_1 : Δ1 ⊢[PRAAx] le one H' := ((shift_le_one hH1_0).wk).wk
  have houter1 : Δ1 ⊢[PRAAx] outerRowModP f p' F' R' S' Z' H' A₀' y' w' aSeq' bSeq' :=
    ((shift_outerRowModP f p F R S Z H A₀ y w aSeq bSeq ▸ houter0.shift).wk).wk
  refine .allI (.impI (.impI ?_))
  ipra_scope x₂ sh2 Δ2 shifting [p', F', R', S', Z', H', A₀', y', w', aSeq', bSeq', x₁]
  have hx₂₁ : Δ2 ⊢[PRAAx] le one x₂ := Prf.hyp1
  have hx₂H : Δ2 ⊢[PRAAx] lt x₂ H'' := Prf.hyp0
  have hx₁₁_2 : Δ2 ⊢[PRAAx] le one x₁' := ((shift_le_one hx₁₁).wk).wk
  have hx₁H_2 : Δ2 ⊢[PRAAx] lt x₁' H'' := ((shift_lt_fm x₁ H' ▸ hx₁H.shift).wk).wk
  have hp1_2 : Δ2 ⊢[PRAAx] le one p'' := ((shift_le_one hp1_1).wk).wk
  have hH1_2 : Δ2 ⊢[PRAAx] le one H'' := ((shift_le_one hH1_1).wk).wk
  have houter2 : Δ2 ⊢[PRAAx] outerRowModP f p'' F'' R'' S'' Z'' H'' A₀'' y'' w'' aSeq'' bSeq'' :=
    ((shift_outerRowModP f p' F' R' S' Z' H' A₀' y' w' aSeq' bSeq' ▸ houter1.shift).wk).wk
  refine .allI (.impI (.impI ?_))
  ipra_scope y₁ sh3 Δ3 shifting [p'', F'', R'', S'', Z'', H'', A₀'', y'', w'', aSeq'', bSeq'', x₁', x₂]
  have hy₁₁ : Δ3 ⊢[PRAAx] le one y₁ := Prf.hyp1
  have hy₁H : Δ3 ⊢[PRAAx] lt y₁ H''' := Prf.hyp0
  have hx₁₁_3 : Δ3 ⊢[PRAAx] le one x₁'' := ((shift_le_one hx₁₁_2).wk).wk
  have hx₁H_3 : Δ3 ⊢[PRAAx] lt x₁'' H''' := ((shift_lt_fm x₁' H'' ▸ hx₁H_2.shift).wk).wk
  have hx₂₁_3 : Δ3 ⊢[PRAAx] le one x₂' := ((shift_le_one hx₂₁).wk).wk
  have hx₂H_3 : Δ3 ⊢[PRAAx] lt x₂' H''' := ((shift_lt_fm x₂ H'' ▸ hx₂H.shift).wk).wk
  have hp1_3 : Δ3 ⊢[PRAAx] le one p''' := ((shift_le_one hp1_2).wk).wk
  have hH1_3 : Δ3 ⊢[PRAAx] le one H''' := ((shift_le_one hH1_2).wk).wk
  have houter3 : Δ3 ⊢[PRAAx] outerRowModP f p''' F''' R''' S''' Z''' H''' A₀''' y''' w''' aSeq''' bSeq''' :=
    ((shift_outerRowModP f p'' F'' R'' S'' Z'' H'' A₀'' y'' w'' aSeq'' bSeq'' ▸ houter2.shift).wk).wk
  refine .allI (.impI (.impI ?_))
  ipra_scope y₂ sh4 Δ4 shifting [p''', F''', R''', S''', Z''', H''', A₀''', y''', w''', aSeq''', bSeq''', x₁'', x₂', y₁]
  have hy₂₁ : Δ4 ⊢[PRAAx] le one y₂ := Prf.hyp1
  have hy₂H : Δ4 ⊢[PRAAx] lt y₂ H'''' := Prf.hyp0
  have hx₁₁_4 : Δ4 ⊢[PRAAx] le one x₁''' := ((shift_le_one hx₁₁_3).wk).wk
  have hx₁H_4 : Δ4 ⊢[PRAAx] lt x₁''' H'''' := ((shift_lt_fm x₁'' H''' ▸ hx₁H_3.shift).wk).wk
  have hx₂₁_4 : Δ4 ⊢[PRAAx] le one x₂'' := ((shift_le_one hx₂₁_3).wk).wk
  have hx₂H_4 : Δ4 ⊢[PRAAx] lt x₂'' H'''' := ((shift_lt_fm x₂' H''' ▸ hx₂H_3.shift).wk).wk
  have hy₁₁_4 : Δ4 ⊢[PRAAx] le one y₁' := ((shift_le_one hy₁₁).wk).wk
  have hy₁H_4 : Δ4 ⊢[PRAAx] lt y₁' H'''' := ((shift_lt_fm y₁ H''' ▸ hy₁H.shift).wk).wk
  have hp1_4 : Δ4 ⊢[PRAAx] le one p'''' := ((shift_le_one hp1_3).wk).wk
  have hH1_4 : Δ4 ⊢[PRAAx] le one H'''' := ((shift_le_one hH1_3).wk).wk
  have houter4 : Δ4 ⊢[PRAAx] outerRowModP f p'''' F'''' R'''' S'''' Z'''' H'''' A₀'''' y'''' w'''' aSeq'''' bSeq'''' :=
    ((shift_outerRowModP f p''' F''' R''' S''' Z''' H''' A₀''' y''' w''' aSeq''' bSeq''' ▸ houter3.shift).wk).wk
  have h11 := outer_pair_at f p'''' F'''' R'''' S'''' Z'''' H'''' A₀'''' y'''' w'''' aSeq'''' bSeq''''
    x₁''' y₁' houter4 hx₁₁_4 hx₁H_4 hy₁₁_4 hy₁H_4 hH1_4
  have h22 := outer_pair_at f p'''' F'''' R'''' S'''' Z'''' H'''' A₀'''' y'''' w'''' aSeq'''' bSeq''''
    x₂'' y₂ houter4 hx₂₁_4 hx₂H_4 hy₂₁ hy₂H hH1_4
  have h12 := outer_pair_at f p'''' F'''' R'''' S'''' Z'''' H'''' A₀'''' y'''' w'''' aSeq'''' bSeq''''
    x₁''' y₂ houter4 hx₁₁_4 hx₁H_4 hy₂₁ hy₂H hH1_4
  have h21 := outer_pair_at f p'''' F'''' R'''' S'''' Z'''' H'''' A₀'''' y'''' w'''' aSeq'''' bSeq''''
    x₂'' y₁' houter4 hx₂₁_4 hx₂H_4 hy₁₁_4 hy₁H_4 hH1_4
  rw [show Syn.shift (Syn.shift (Syn.shift (Syn.shift (cyclicFuncSeq f p F R S H A₀ Z y)))) =
      cyclicFuncSeq f p'''' F'''' R'''' S'''' H'''' A₀'''' Z'''' y'''' by
        dsimp only [p'''', p''', p'', p', F'''', F''', F'', F', R'''', R''', R'', R',
          S'''', S''', S'', S', H'''', H''', H'', H', A₀'''', A₀''', A₀'', A₀',
          Z'''', Z''', Z'', Z', y'''', y''', y'', y', sh4, sh3, sh2, sh1]
        simp only [Syn.shift, subst_cyclicFuncSeq]]
  exact rank_one_scalar_minor_mod_p p'''' w'''' (entry aSeq'''' x₁''') (entry aSeq'''' x₂'')
    (entry bSeq'''' y₁') (entry bSeq'''' y₂) _ _ _ _ hp1_4 h11 h22 h12 h21

end SingleRowLinearFunctionalObstruction

/-! ## Section 3: First-Visible-Coordinate Obstruction Over `R₀ = 𝔽_p[X]/(X^I)` -/

section FirstVisibleCoordinateObstruction

open MonicCoefficients (binomial_root monic_unit_action)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (basisSumBody)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (subst_basis)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_sequence)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

omit [Coefficients] in
private theorem add_lt_left (c : PTm n) {a b : PTm n} (h : Γ ⊢[PRAAx] lt a b) :
    Γ ⊢[PRAAx] lt (c + a) (c + b) :=
  le_congr (by ipra_ring : Γ ⊢[PRAAx] c + succ a ≐ succ (c + a)) (.eqRefl _) (add_le_add_left c h)

omit [Coefficients] in
private theorem add_lt_right {a b : PTm n} (c : PTm n) (h : Γ ⊢[PRAAx] lt a b) :
    Γ ⊢[PRAAx] lt (a + c) (b + c) :=
  le_congr (by ipra_ring : Γ ⊢[PRAAx] succ a + c ≐ succ (a + c)) (.eqRefl _) (add_le_add_right c h)

omit [Coefficients] in
private theorem shift_prime (p : PTm n) : (prime p).shift = prime (Syn.shift p) :=
  subst_prime _ p

omit [Coefficients] in
private theorem rem_self_zero (p : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] rem p p ≐ zero := by
  have hp_pos := Common.pos_of_one_le hp
  have h0p : Γ ⊢[PRAAx] lt zero p := lt_congr (.eqRefl zero) hp_pos.eqSymm (Order.lt_succ_of_le (zero_le (pred p)))
  exact (div_mod_unique_at hp_pos (by ipra_ring : Γ ⊢[PRAAx] p ≐ p * one + zero) h0p).andE₂

omit [Coefficients] in
private theorem rem_idem {p a : PTm n} (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] rem (rem a p) p ≐ rem a p := by
  have hp_pos := Common.pos_of_one_le hp
  exact (Division.div_mod_of_lt hp_pos (div_mod_at hp_pos).andE₂).andE₂

omit [Coefficients] in
private theorem sum_const_zero (N x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (zero : PTm 2)) N x ≐ zero := by
  have hall : Γ ⊢[PRAAx] Fm.all (ap2 (sumF (zero : PTm 2)) (var 0) (Syn.shift x) ≐ zero) := by
    refine PRA.qfInd _ trivial ?_ ?_ <;> ipra_ind_simp [subst_ap2, PTm.subst_zero, Syn.subst_shift]
    · exact sum_zero (zero : PTm 2) _
    · refine (sum_succ (zero : PTm 2) (var 0) (Syn.shift x)).eqTrans ?_
      change _ ⊢[PRAAx] ap2 (sumF (zero : PTm 2)) (var 0) (Syn.shift x) +
          inst2 (zero : PTm 2) (var 0) (Syn.shift x) ≐ zero
      have hz : ((ap2 (sumF (zero : PTm 2)) (var 0) (Syn.shift x) ≐ zero) :: Γ.map Fm.shift) ⊢[PRAAx]
          inst2 (zero : PTm 2) (var 0) (Syn.shift x) ≐ zero := by
        simp only [inst2, PTm.subst_zero]; exact .eqRefl zero
      exact (congrAdd Prf.hyp0 hz).eqTrans (add_zero zero)
  have hinst := hall.allE N
  simp only [Fm.subst_eq, subst_ap2, PTm.subst_zero, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift] at hinst
  exact hinst

/-- In `R₀ = 𝔽_p[X]/(X^I)` (`R = 0`), the generator `X = basis p I one` satisfies `X^I = 0`. -/
theorem r0_generator_nilpotent [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
    (p F S : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le two F) :
    Γ ⊢[PRAAx] coeffPower p F zero S (basis p F one) F ≐ coeffZero p F := by
  have hp1 := le_trans Common.one_le_two hp
  have hp_pos := Common.pos_of_one_le hp1
  have hlt0p : Γ ⊢[PRAAx] lt zero p := lt_congr (.eqRefl zero) hp_pos.eqSymm (Order.lt_succ_of_le (zero_le (pred p)))
  have hroot : Γ ⊢[PRAAx] LeanProofs.IPRA.AnalyticNumberTheory.GRH.rootOf p zero ≐ zero := by
    unfold LeanProofs.IPRA.AnalyticNumberTheory.GRH.rootOf
    exact (congrAp2 remF (monus_zero p) (.eqRefl p)).eqTrans (rem_self_zero p hp1)
  have hbin := binomial_root p F S zero hp hF hlt0p
  have hswap : Γ ⊢[PRAAx] coeffPower p F zero S (basis p F one) F ≐
      coeffPower p F (LeanProofs.IPRA.AnalyticNumberTheory.GRH.rootOf p zero) S (basis p F one) F := by
    ipra_congr (coeffPower (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
      with [.eqRefl p, .eqRefl F, hroot.eqSymm, .eqRefl S, .eqRefl (basis p F one), .eqRefl F]
      using [subst_coeffPower]
  exact hswap.eqTrans (hbin.eqTrans (coeff_scale_zero p F _ hp1))

/-- Any power `X^m` with `I ≤ m` vanishes in `R₀ = 𝔽_p[X]/(X^I)`. -/
theorem r0_generator_power_zero_of_ge [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
    (p F S m : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le two F)
    (hm : Γ ⊢[PRAAx] le F m) :
    Γ ⊢[PRAAx] coeffPower p F zero S (basis p F one) m ≐ coeffZero p F := by
  have hp1 := le_trans Common.one_le_two hp
  have hF1 := le_trans Common.one_le_two hF
  have hR0 : Γ ⊢[PRAAx] lt zero (pw p F) := pw_one_le hp1 F
  exact coeff_power_zero_of_le p F zero S (basis p F one) F m hp hF1 hR0
    (r0_generator_nilpotent p F S hp hF) hm

/-- Multiplication of basis vectors `basis p F i · basis p F j = basis p F (i + j)` when `i + j < F`. -/
theorem r0_basis_mul_lt [ModularCoefficients] [MonicCoefficients]
    (p F S i j : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le two F)
    (hi : Γ ⊢[PRAAx] lt i F) (hj : Γ ⊢[PRAAx] lt j F) (hij : Γ ⊢[PRAAx] lt (i + j) F) :
    Γ ⊢[PRAAx] coeffMul p F zero S (basis p F i) (basis p F j) ≐ basis p F (i + j) := by
  have hp1 := le_trans Common.one_le_two hp
  have hF1 := le_trans Common.one_le_two hF
  have hR0 : Γ ⊢[PRAAx] lt zero (pw p F) := pw_one_le hp1 F
  refine (mul_pair_congr p F zero S
    (generator_power p F zero S i hp hF hR0 hi).eqSymm
    (generator_power p F zero S j hp hF hR0 hj).eqSymm).eqTrans ?_
  exact (coeff_power_add p F zero S (basis p F one) i j hp hF1 hR0).eqSymm.eqTrans
    (generator_power p F zero S (i + j) hp hF hR0 hij)

/-- Multiplication of basis vectors vanishes when `F ≤ i + j` in `R₀ = 𝔽_p[X]/(X^F)`. -/
theorem r0_basis_mul_ge [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
    (p F S i j : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le two F)
    (hi : Γ ⊢[PRAAx] lt i F) (hj : Γ ⊢[PRAAx] lt j F) (hij : Γ ⊢[PRAAx] le F (i + j)) :
    Γ ⊢[PRAAx] coeffMul p F zero S (basis p F i) (basis p F j) ≐ coeffZero p F := by
  have hp1 := le_trans Common.one_le_two hp
  have hF1 := le_trans Common.one_le_two hF
  have hR0 : Γ ⊢[PRAAx] lt zero (pw p F) := pw_one_le hp1 F
  refine (mul_pair_congr p F zero S
    (generator_power p F zero S i hp hF hR0 hi).eqSymm
    (generator_power p F zero S j hp hF hR0 hj).eqSymm).eqTrans ?_
  exact (coeff_power_add p F zero S (basis p F one) i j hp hF1 hR0).eqSymm.eqTrans
    (r0_generator_power_zero_of_ge p F S (i + j) hp hF hij)

private theorem zero_entry_at [ModularCoefficients] [CoordinateCoefficients]
    (p F k : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hk : Γ ⊢[PRAAx] lt k F) :
    Γ ⊢[PRAAx] entry (coeffZero p F) k ≐ zero := by
  have hz : Γ ⊢[PRAAx] entry (coeffZero p F) k ≐ entry (coeffScale p F zero (coeffZero p F)) k :=
    entry_congr (coeff_scale_zero p F (coeffZero p F) hp).eqSymm (.eqRefl k)
  rw [CoordinateCoefficients.coordinate_scale] at hz
  exact hz.eqTrans ((scalar_vector_at p F zero (coeffZero p F) k hk).eqTrans
    ((congrAp2 remF (zero_mul _) (.eqRefl p)).eqTrans (rem_zero p)))

private def r0BasisArgs (p F S j A : PTm n) : PTm n :=
  pairT (pairT (pairT p F) (pairT S j)) A
omit [Coefficients] in
ipra_subst r0BasisArgs

omit [Coefficients] in
private theorem shift_r0BasisArgs (p F S j A : PTm n) :
    Syn.shift (r0BasisArgs p F S j A) =
      r0BasisArgs (Syn.shift p) (Syn.shift F) (Syn.shift S) (Syn.shift j) (Syn.shift A) := by
  simp only [Syn.shift, subst_r0BasisArgs]

private def r0BasisBody : PTm 2 :=
  coeffMul (fstT (fstT (fstT (var 1)))) (sndT (fstT (fstT (var 1)))) zero (fstT (sndT (fstT (var 1))))
    (coeffPower (fstT (fstT (fstT (var 1)))) (sndT (fstT (fstT (var 1)))) zero (fstT (sndT (fstT (var 1))))
      (basis (fstT (fstT (fstT (var 1)))) (sndT (fstT (fstT (var 1)))) one) (sndT (sndT (fstT (var 1)))))
    (coeffScale (fstT (fstT (fstT (var 1)))) (sndT (fstT (fstT (var 1))))
      (entry (sndT (var 1)) (var 0))
      (basis (fstT (fstT (fstT (var 1)))) (sndT (fstT (fstT (var 1)))) (var 0)))

private theorem inst2_r0BasisBody (p F S j A i : PTm n) :
    Γ ⊢[PRAAx] inst2 r0BasisBody i (r0BasisArgs p F S j A) ≐
      coeffMul p F zero S (coeffPower p F zero S (basis p F one) j)
        (coeffScale p F (entry A i) (basis p F i)) := by
  unfold inst2 r0BasisBody
  simp only [subst_coeffMul, subst_coeffPower, subst_coeffScale, subst_basis, subst_entry,
    subst_fstT, subst_sndT, Syn.subst_var, PTm.subst_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hp_eq : Γ ⊢[PRAAx] fstT (fstT (fstT (r0BasisArgs p F S j A))) ≐ p := by
    unfold r0BasisArgs
    exact (congrFst (congrFst (fst_pair _ A))).eqTrans ((congrFst (fst_pair _ _)).eqTrans (fst_pair p F))
  have hF_eq : Γ ⊢[PRAAx] sndT (fstT (fstT (r0BasisArgs p F S j A))) ≐ F := by
    unfold r0BasisArgs
    exact (congrSnd (congrFst (fst_pair _ A))).eqTrans ((congrSnd (fst_pair _ _)).eqTrans (snd_pair p F))
  have hS_eq : Γ ⊢[PRAAx] fstT (sndT (fstT (r0BasisArgs p F S j A))) ≐ S := by
    unfold r0BasisArgs
    exact (congrFst (congrSnd (fst_pair _ A))).eqTrans ((congrFst (snd_pair _ _)).eqTrans (fst_pair S j))
  have hj_eq : Γ ⊢[PRAAx] sndT (sndT (fstT (r0BasisArgs p F S j A))) ≐ j := by
    unfold r0BasisArgs
    exact (congrSnd (congrSnd (fst_pair _ A))).eqTrans ((congrSnd (snd_pair _ _)).eqTrans (snd_pair S j))
  have hA_eq : Γ ⊢[PRAAx] sndT (r0BasisArgs p F S j A) ≐ A := snd_pair _ A
  ipra_congr (coeffMul (var 0) (var 1) zero (var 2)
      (coeffPower (var 0) (var 1) zero (var 2) (basis (var 0) (var 1) one) (var 3))
      (coeffScale (var 0) (var 1) (entry (var 4) (var 5)) (basis (var 0) (var 1) (var 5))) : PTm 6)
    with [hp_eq, hF_eq, hS_eq, hj_eq, hA_eq, .eqRefl i] using
    [subst_coeffMul, subst_coeffPower, subst_coeffScale, subst_basis, subst_entry,
     PTm.subst_zero, PTm.subst_succ]

private theorem r0_mul_power_coord_sum [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
    (p I S j A k : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hI : Γ ⊢[PRAAx] le two I)
    (hk : Γ ⊢[PRAAx] lt k I) :
    Γ ⊢[PRAAx] rem (entry (coeffMul p I zero S (coeffPower p I zero S (basis p I one) j) A) k) p ≐
      rem (ap2 (sumF (funcCompBody coordFuncBody r0BasisBody)) I (pairT (r0BasisArgs p I S j A) k)) p := by
  have hp1 := le_trans Common.one_le_two hp
  have hI1 := le_trans Common.one_le_two hI
  let B := coeffPower p I zero S (basis p I one) j
  have hred : Γ ⊢[PRAAx] coeffMul p I zero S B A ≐ coeffMul p I zero S B (coeffScale p I one A) :=
    (one_product p I zero S B A hp1).eqSymm.eqTrans (coeff_scalar_right p I zero S one B A hp1 hI1).eqSymm
  have hcb : Γ ⊢[PRAAx] coeffMul p I zero S B A ≐
      coeffMul p I zero S B (coeffSum basisSumBody p I I (pairT p (pairT I A))) :=
    hred.eqTrans (mul_pair_congr p I zero S (.eqRefl B) (coordinate_basis_sum p I A hp).eqSymm)
  have hfold : Γ ⊢[PRAAx] coeffMul p I zero S B (coeffSum basisSumBody p I I (pairT p (pairT I A))) ≐
      coeffSum r0BasisBody p I I (r0BasisArgs p I S j A) := by
    refine fold_product basisSumBody r0BasisBody p I zero S B I (pairT p (pairT I A))
      (r0BasisArgs p I S j A) hp1 (.allI (.impI ?_))
    ipra_scope i sh Δ1 shifting [p, I, S, j, A, B]
    have hB_eq : B' = coeffPower p' I' zero S' (basis p' I' one) j' := by
      dsimp only [B', B, sh]
      simp only [Syn.shift, subst_coeffPower, subst_basis, PTm.subst_succ, PTm.subst_zero]; rfl
    have h1 := coordinate_basis_at (Γ := Δ1) p' I' A' i
    have h2 : Δ1 ⊢[PRAAx] coeffMul p' I' zero S' B' (inst2 basisSumBody i (pairT p' (pairT I' A'))) ≐
        coeffMul p' I' zero S' B' (coeffScale p' I' (entry A' i) (basis p' I' i)) :=
      mul_pair_congr p' I' zero S' (.eqRefl B') h1
    have h3 : Δ1 ⊢[PRAAx] coeffMul p' I' zero S' B' (coeffScale p' I' (entry A' i) (basis p' I' i)) ≐
        inst2 r0BasisBody i (r0BasisArgs p' I' S' j' A') := by
      rw [hB_eq]
      exact (inst2_r0BasisBody p' I' S' j' A' i).eqSymm
    dsimp only [r0BasisArgs, sh] at h3 ⊢
    rw [shift_zero_tm,
        show Syn.shift (pairT p (pairT I A)) = pairT p' (pairT I' A') by
          simp only [shift_pair_tm]; rfl,
        show Syn.shift (pairT (pairT (pairT p I) (pairT S j)) A) =
            pairT (pairT (pairT p' I') (pairT S' j')) A' by
          simp only [shift_pair_tm]; rfl]
    exact h2.eqTrans h3
  have hsum_eq : Γ ⊢[PRAAx] entry (coeffMul p I zero S B A) k ≐
      inst2 coordFuncBody (coeffSum r0BasisBody p I I (r0BasisArgs p I S j A)) k := by
    refine entry_congr (hcb.eqTrans hfold) (.eqRefl k) |>.eqTrans ?_
    rw [show inst2 coordFuncBody (coeffSum r0BasisBody p I I (r0BasisArgs p I S j A)) k =
        entry (coeffSum r0BasisBody p I I (r0BasisArgs p I S j A)) k by
          simp only [coordFuncBody, inst2, subst_entry, Syn.subst_var,
            Matrix.cons_val_zero, Matrix.cons_val_one]]
    exact .eqRefl _
  have hlin := coord_functional_linear p I k hp1 hk
  exact (congrAp2 remF hsum_eq (.eqRefl p)).eqTrans
    (linear_functional_sum_mod_p coordFuncBody r0BasisBody p I I (r0BasisArgs p I S j A) k hp1 hlin)

private theorem r0_coord_summand_eq [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
    (p I S j A k i : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hI : Γ ⊢[PRAAx] le two I)
    (hi : Γ ⊢[PRAAx] lt i I) (hk : Γ ⊢[PRAAx] lt k I) :
    ((Γ ⊢[PRAAx] lt (j + i) I) →
      (Γ ⊢[PRAAx] rem (inst2 (funcCompBody coordFuncBody r0BasisBody) i (pairT (r0BasisArgs p I S j A) k)) p ≐
        rem (entry A i * eqb k (j + i)) p)) ∧
    ((Γ ⊢[PRAAx] le I (j + i)) →
      (Γ ⊢[PRAAx] rem (inst2 (funcCompBody coordFuncBody r0BasisBody) i (pairT (r0BasisArgs p I S j A) k)) p ≐ zero)) := by
  have hp1 := le_trans Common.one_le_two hp
  have hI1 := le_trans Common.one_le_two hI
  have hR0 : Γ ⊢[PRAAx] lt zero (pw p I) := pw_one_le hp1 I
  have hcomp : Γ ⊢[PRAAx] inst2 (funcCompBody coordFuncBody r0BasisBody) i (pairT (r0BasisArgs p I S j A) k) ≐
      entry (coeffScale p I (entry A i)
        (coeffPower p I zero S (basis p I one) (j + i))) k := by
    refine (inst2_funcCompBody coordFuncBody r0BasisBody i (r0BasisArgs p I S j A) k).eqTrans ?_
    have hbody := inst2_r0BasisBody (Γ := Γ) p I S j A i
    have hcoord : Γ ⊢[PRAAx] inst2 coordFuncBody (inst2 r0BasisBody i (r0BasisArgs p I S j A)) k ≐
        entry (coeffMul p I zero S (coeffPower p I zero S (basis p I one) j)
          (coeffScale p I (entry A i) (basis p I i))) k := by
      simp only [coordFuncBody, inst2, subst_entry, Syn.subst_var,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact entry_congr hbody (.eqRefl k)
    have hsc : Γ ⊢[PRAAx] coeffMul p I zero S (coeffPower p I zero S (basis p I one) j)
        (coeffScale p I (entry A i) (basis p I i)) ≐
        coeffScale p I (entry A i) (coeffPower p I zero S (basis p I one) (j + i)) := by
      refine (coeff_scalar_right p I zero S (entry A i)
        (coeffPower p I zero S (basis p I one) j) (basis p I i) hp1 hI1).eqTrans ?_
      refine scalar_right_congr p I (entry A i) ?_
      refine (mul_pair_congr p I zero S (.eqRefl _)
        (generator_power p I zero S i hp hI hR0 hi).eqSymm).eqTrans ?_
      exact (coeff_power_add p I zero S (basis p I one) j i hp hI1 hR0).eqSymm
    exact hcoord.eqTrans (entry_congr hsc (.eqRefl k))
  refine ⟨fun hji => ?_, fun hji => ?_⟩
  · have hbas := generator_power p I zero S (j + i) hp hI hR0 hji
    have hsc := scalar_right_congr p I (entry A i) hbas
    have he1 := hcomp.eqTrans (entry_congr hsc (.eqRefl k))
    rw [CoordinateCoefficients.coordinate_scale] at he1
    have he2 := (he1.eqTrans (scalar_vector_at p I (entry A i) (basis p I (j + i)) k hk)).eqTrans
      (congrAp2 remF (congrMul (.eqRefl _) (basis_at p I (j + i) k hp hk)) (.eqRefl p))
    exact (congrAp2 remF he2 (.eqRefl p)).eqTrans (rem_idem hp1)
  · have hpow0 := r0_generator_power_zero_of_ge p I S (j + i) hp hI hji
    have he1 := hcomp.eqTrans (entry_congr ((scalar_right_congr p I (entry A i) hpow0).eqTrans
      (scalar_zero_vec p I (entry A i))) (.eqRefl k))
    exact (congrAp2 remF (he1.eqTrans (zero_entry_at p I k hp1 hk)) (.eqRefl p)).eqTrans (rem_zero p)

private theorem r0_coord_summand_ne_zero [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
    (p I S j A k i : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hI : Γ ⊢[PRAAx] le two I)
    (hi : Γ ⊢[PRAAx] lt i I) (hk : Γ ⊢[PRAAx] lt k I) (hne : Γ ⊢[PRAAx] neg (k ≐ j + i)) :
    Γ ⊢[PRAAx] rem (inst2 (funcCompBody coordFuncBody r0BasisBody) i (pairT (r0BasisArgs p I S j A) k)) p ≐ zero := by
  refine .orE (lt_or_le (j + i) I) ?_ ?_
  · have h1' : (lt (j + i) I :: Γ) ⊢[PRAAx]
        rem (inst2 (funcCompBody coordFuncBody r0BasisBody) i (pairT (r0BasisArgs p I S j A) k)) p ≐
        rem (entry A i * eqb k (j + i)) p :=
      (r0_coord_summand_eq p I S j A k i hp.wk hI.wk hi.wk hk.wk).1 Prf.hyp0
    exact h1'.eqTrans ((congrAp2 remF ((congrMul (.eqRefl _) (eqb_of_ne hne.wk)).eqTrans (mul_zero _))
      (.eqRefl p)).eqTrans (rem_zero p))
  · exact (r0_coord_summand_eq p I S j A k i hp.wk hI.wk hi.wk hk.wk).2 Prf.hyp0

/-- Multiplying `A` by `X^j` in `R₀ = 𝔽_p[X]/(X^I)` vanishes modulo `p` at all coordinates `k < j`. -/
theorem r0_mul_power_coord_zero [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
    (p I S j A k : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hI : Γ ⊢[PRAAx] le two I)
    (hk : Γ ⊢[PRAAx] lt k I) (hkj : Γ ⊢[PRAAx] lt k j) :
    Γ ⊢[PRAAx] dvd p (entry (coeffMul p I zero S (coeffPower p I zero S (basis p I one) j) A) k) := by
  have hp1 := le_trans Common.one_le_two hp
  have hp_pos := Common.pos_of_one_le hp1
  have hsum := r0_mul_power_coord_sum p I S j A k hp hI hk
  have hpt : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift I) ⟶
      rem (inst2 (funcCompBody coordFuncBody r0BasisBody) (var 0) (Syn.shift (pairT (r0BasisArgs p I S j A) k)))
        (Syn.shift p) ≐
      rem (inst2 (zero : PTm 2) (var 0) (Syn.shift zero)) (Syn.shift p)) := by
    refine .allI (.impI ?_)
    ipra_scope i sh Δ1 shifting [p, I, S, j, A, k]
    have hi : Δ1 ⊢[PRAAx] lt i I' := Prf.hyp0
    have hkj' : Δ1 ⊢[PRAAx] lt k' j' := (shift_lt_fm k j ▸ hkj.shift).wk
    have hne : Δ1 ⊢[PRAAx] neg (k' ≐ j' + i) := by
      refine .impI ?_
      have hlt : ((k' ≐ j' + i) :: Δ1) ⊢[PRAAx] lt k' (j' + i) :=
        lt_of_lt_of_le hkj'.wk (le_add_right j' i)
      exact lt_irrefl k' Fm.bot (lt_congr (.eqRefl k') Prf.hyp0.eqSymm hlt)
    have hL := r0_coord_summand_ne_zero p' I' S' j' A' k' i
      (shift_le_two hp).wk (shift_le_two hI).wk hi (shift_lt_fm k I ▸ hk.shift).wk hne
    have hR : Δ1 ⊢[PRAAx] rem (inst2 (zero : PTm 2) i (Syn.shift zero)) p' ≐ zero := by
      simp only [inst2, PTm.subst_zero]; exact rem_zero p'
    rw [show Syn.shift (pairT (r0BasisArgs p I S j A) k) = pairT (r0BasisArgs p' I' S' j' A') k' by
      simp only [shift_pair_tm, shift_r0BasisArgs]; rfl]
    exact hL.eqTrans hR.eqSymm
  exact hsum.eqTrans ((sum_congr_mod _ (zero : PTm 2) hp_pos hpt).eqTrans
    ((congrAp2 remF (sum_const_zero I zero) (.eqRefl p)).eqTrans (rem_zero p)))

/-- Multiplying `A` by `X^j` in `R₀ = 𝔽_p[X]/(X^I)` shifts coordinate `k - j` to `k` modulo `p` for `j ≤ k < I`. -/
theorem r0_mul_power_coord_shift [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
    (p I S j A k : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hI : Γ ⊢[PRAAx] le two I)
    (hk : Γ ⊢[PRAAx] lt k I) (hjk : Γ ⊢[PRAAx] le j k) :
    Γ ⊢[PRAAx] rem (entry (coeffMul p I zero S (coeffPower p I zero S (basis p I one) j) A) k) p ≐
      rem (entry A (monus k j)) p := by
  have hp1 := le_trans Common.one_le_two hp
  have hp_pos := Common.pos_of_one_le hp1
  let g := funcCompBody coordFuncBody r0BasisBody
  let x := pairT (r0BasisArgs p I S j A) k
  let i₀ := monus k j
  let K := monus I (succ i₀)
  have hji₀ : Γ ⊢[PRAAx] j + i₀ ≐ k := (eq_add_of_le hjk).eqSymm
  have hi₀_le_k : Γ ⊢[PRAAx] le i₀ k := le_congr (.eqRefl i₀) hji₀ (le_add_left i₀ j)
  have hi₀_lt_I : Γ ⊢[PRAAx] lt i₀ I := lt_of_le_of_lt hi₀_le_k hk
  have hsucc_i₀_le : Γ ⊢[PRAAx] le (succ i₀) I := hi₀_lt_I
  have hI_split : Γ ⊢[PRAAx] I ≐ i₀ + (one + K) :=
    (eq_add_of_le hsucc_i₀_le).eqTrans (by ipra_ring)
  have hsplit1 := (congrAp2 (sumF g) hI_split (.eqRefl x)).eqTrans (sum_split g i₀ (one + K) x)
  have hsplit2 := sum_split (Γ := Γ) (offB g) one K (pairT i₀ x)
  have hmid_one : Γ ⊢[PRAAx] ap2 (sumF (offB g)) one (pairT i₀ x) ≐ inst2 g i₀ x := by
    refine (sum_succ (offB g) zero (pairT i₀ x)).eqTrans ?_
    refine (congrAdd (sum_zero (offB g) (pairT i₀ x)) (.eqRefl _)).eqTrans ((zero_add _).eqTrans ?_)
    change Γ ⊢[PRAAx] inst2 (offB g) zero (pairT i₀ x) ≐ inst2 g i₀ x
    exact (inst2_offB_pair g zero i₀ x).eqTrans (congrInst2 g (add_zero i₀) (.eqRefl x))
  have hpref_zero : Γ ⊢[PRAAx] rem (ap2 (sumF g) i₀ x) p ≐ zero := by
    have hpt : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift i₀) ⟶
        rem (inst2 g (var 0) (Syn.shift x)) (Syn.shift p) ≐
        rem (inst2 (zero : PTm 2) (var 0) (Syn.shift zero)) (Syn.shift p)) := by
      refine .allI (.impI ?_)
      ipra_scope u sh Δ1 shifting [p, I, S, j, A, k, i₀, x]
      have hu : Δ1 ⊢[PRAAx] lt u i₀' := Prf.hyp0
      have huI : Δ1 ⊢[PRAAx] lt u I' := lt_of_lt_of_le hu (le_of_lt (shift_lt_fm i₀ I ▸ hi₀_lt_I.shift).wk)
      have hji₀' : Δ1 ⊢[PRAAx] j' + i₀' ≐ k' := by
        have hs : Δ1 ⊢[PRAAx] Syn.shift (j + i₀) ≐ k' := (shift_eq_fm (j + i₀) k ▸ hji₀.shift).wk
        simpa only [shift_add_tm] using hs
      have hne : Δ1 ⊢[PRAAx] neg (k' ≐ j' + u) := by
        refine .impI ?_
        have hlt : ((k' ≐ j' + u) :: Δ1) ⊢[PRAAx] lt (j' + u) k' :=
          lt_congr (.eqRefl (j' + u)) hji₀'.wk (add_lt_left j' hu.wk)
        exact lt_irrefl k' Fm.bot (lt_congr Prf.hyp0.eqSymm (.eqRefl k') hlt)
      have hL := r0_coord_summand_ne_zero p' I' S' j' A' k' u
        (shift_le_two hp).wk (shift_le_two hI).wk huI (shift_lt_fm k I ▸ hk.shift).wk hne
      have hR : Δ1 ⊢[PRAAx] rem (inst2 (zero : PTm 2) u (Syn.shift zero)) p' ≐ zero := by
        simp only [inst2, PTm.subst_zero]; exact rem_zero p'
      have hx' : x' = pairT (r0BasisArgs p' I' S' j' A') k' := by
        dsimp only [x', x, sh]; simp only [shift_pair_tm, shift_r0BasisArgs]; rfl
      change Δ1 ⊢[PRAAx] rem (inst2 (funcCompBody coordFuncBody r0BasisBody) u x') p' ≐
        rem (inst2 (zero : PTm 2) u (Syn.shift zero)) p'
      rw [hx']
      exact hL.eqTrans hR.eqSymm
    exact (sum_congr_mod g (zero : PTm 2) hp_pos hpt).eqTrans
      ((congrAp2 remF (sum_const_zero i₀ zero) (.eqRefl p)).eqTrans (rem_zero p))
  have htail_zero : Γ ⊢[PRAAx] rem (ap2 (sumF (offB (offB g))) K (pairT one (pairT i₀ x))) p ≐ zero := by
    have hpt : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift K) ⟶
        rem (inst2 (offB (offB g)) (var 0) (Syn.shift (pairT one (pairT i₀ x)))) (Syn.shift p) ≐
        rem (inst2 (zero : PTm 2) (var 0) (Syn.shift zero)) (Syn.shift p)) := by
      refine .allI (.impI ?_)
      ipra_scope u sh Δ1 shifting [p, I, S, j, A, k, i₀, K, x]
      have hu : Δ1 ⊢[PRAAx] lt u K' := Prf.hyp0
      have hji₀' : Δ1 ⊢[PRAAx] j' + i₀' ≐ k' := by
        have hs : Δ1 ⊢[PRAAx] Syn.shift (j + i₀) ≐ k' := (shift_eq_fm (j + i₀) k ▸ hji₀.shift).wk
        simpa only [shift_add_tm] using hs
      have hI_split' : Δ1 ⊢[PRAAx] I' ≐ i₀' + (one + K') := by
        have hs : Δ1 ⊢[PRAAx] Syn.shift I ≐ Syn.shift (i₀ + (one + K)) :=
          (shift_eq_fm I (i₀ + (one + K)) ▸ hI_split.shift).wk
        simpa only [shift_add_tm, shift_one_tm] using hs
      let idx := succ i₀' + u
      have hidx_eq : Δ1 ⊢[PRAAx] i₀' + (one + u) ≐ idx := by dsimp only [idx]; ipra_ring
      have hidx_lt : Δ1 ⊢[PRAAx] lt idx I' :=
        lt_congr hidx_eq hI_split'.eqSymm (add_lt_left i₀' (add_lt_left one hu))
      have hne : Δ1 ⊢[PRAAx] neg (k' ≐ j' + idx) := by
        refine .impI ?_
        have hlt1 : ((k' ≐ j' + idx) :: Δ1) ⊢[PRAAx] lt i₀' idx :=
          lt_of_lt_of_le (Order.lt_succ_of_le (le_refl i₀')) (le_add_right (succ i₀') u)
        have hlt2 : ((k' ≐ j' + idx) :: Δ1) ⊢[PRAAx] lt k' (j' + idx) :=
          lt_congr hji₀'.wk (.eqRefl _) (add_lt_left j' hlt1)
        exact lt_irrefl k' Fm.bot (lt_congr (.eqRefl k') Prf.hyp0.eqSymm hlt2)
      have heval : Δ1 ⊢[PRAAx] inst2 (offB (offB g)) u (Syn.shift (pairT one (pairT i₀ x))) ≐
          inst2 g idx x' := by
        have hsh : Syn.shift (pairT one (pairT i₀ x)) = pairT one (pairT i₀' x') := by
          simp only [shift_pair_tm, shift_one_tm]; rfl
        rw [hsh]
        exact (inst2_offB_pair (offB g) u one (pairT i₀' x')).eqTrans
          ((inst2_offB_pair g (one + u) i₀' x').eqTrans (congrInst2 g hidx_eq (.eqRefl x')))
      have hx' : x' = pairT (r0BasisArgs p' I' S' j' A') k' := by
        dsimp only [x', x, sh]; simp only [shift_pair_tm, shift_r0BasisArgs]; rfl
      have hL := r0_coord_summand_ne_zero p' I' S' j' A' k' idx
        (shift_le_two hp).wk (shift_le_two hI).wk hidx_lt (shift_lt_fm k I ▸ hk.shift).wk hne
      have hR : Δ1 ⊢[PRAAx] rem (inst2 (zero : PTm 2) u (Syn.shift zero)) p' ≐ zero := by
        simp only [inst2, PTm.subst_zero]; exact rem_zero p'
      refine (congrAp2 remF heval (.eqRefl p')).eqTrans ?_
      dsimp only [g]; rw [hx']
      exact hL.eqTrans hR.eqSymm
    exact (sum_congr_mod _ (zero : PTm 2) hp_pos hpt).eqTrans
      ((congrAp2 remF (sum_const_zero K zero) (.eqRefl p)).eqTrans (rem_zero p))
  have hmid_val : Γ ⊢[PRAAx] rem (inst2 g i₀ x) p ≐ rem (entry A i₀) p := by
    have hji_lt : Γ ⊢[PRAAx] lt (j + i₀) I := lt_congr hji₀.eqSymm (.eqRefl I) hk
    have he := (r0_coord_summand_eq p I S j A k i₀ hp hI hi₀_lt_I hk).1 hji_lt
    exact he.eqTrans (congrAp2 remF ((congrMul (.eqRefl _) (eqb_of_eq hji₀.eqSymm)).eqTrans
      (Common.mul_one_right _)) (.eqRefl p))
  have hall_sum : Γ ⊢[PRAAx] rem (ap2 (sumF g) I x) p ≐ rem (entry A i₀) p := by
    refine (congrAp2 remF (hsplit1.eqTrans (congrAdd (.eqRefl _) (hsplit2.eqTrans
      (congrAdd hmid_one (.eqRefl _))))) (.eqRefl p)).eqTrans ?_
    refine (rem_add_congr hp_pos (hpref_zero.eqTrans (rem_zero p).eqSymm)
      (rem_add_congr hp_pos hmid_val (htail_zero.eqTrans (rem_zero p).eqSymm))).eqTrans ?_
    exact congrAp2 remF ((zero_add _).eqTrans (add_zero _)) (.eqRefl p)
  exact (r0_mul_power_coord_sum p I S j A k hp hI hk).eqTrans hall_sum

private theorem coeff_sum_reduced [CoordinateCoefficients] (g : PTm 2) (q F M x : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffScale q F one (coeffSum g q F M x) ≐ coeffSum g q F M x := by
  refine .orE (zero_or_succ M) ?_ ?_
  · have hM : ((M ≐ zero) :: Γ) ⊢[PRAAx] coeffSum g q F M x ≐ coeffZero q F := by
      have hs : ((M ≐ zero) :: Γ) ⊢[PRAAx] coeffSum g q F M x ≐ coeffSum g q F zero x := by
        ipra_rw [(Prf.hyp0 : ((M ≐ zero) :: Γ) ⊢[PRAAx] M ≐ zero)] using [subst_coeffSum]
      exact hs.eqTrans (coeff_sum_zero g q F x)
    exact (scalar_right_congr q F one hM).eqTrans ((scalar_zero_vec q F one).eqTrans hM.eqSymm)
  · have hM : ((M ≐ succ (pred M)) :: Γ) ⊢[PRAAx] coeffSum g q F M x ≐
        coeffAdd q F (coeffSum g q F (pred M) x) (inst2 g (pred M) x) := by
      have hs : ((M ≐ succ (pred M)) :: Γ) ⊢[PRAAx] coeffSum g q F M x ≐ coeffSum g q F (succ (pred M)) x := by
        ipra_congr (coeffSum g (var 0) (var 1) (var 2) (var 3) : PTm 4) with
          [.eqRefl q, .eqRefl F, (Prf.hyp0 : ((M ≐ succ (pred M)) :: Γ) ⊢[PRAAx] M ≐ succ (pred M)), .eqRefl x]
          using [subst_coeffSum]
      exact hs.eqTrans (coeff_sum_succ g q F (pred M) x)
    exact (scalar_right_congr q F one hM).eqTrans
      ((coeff_add_reduced_any q F _ _ hq.wk).eqTrans hM.eqSymm)

/-- Splitting a `coeffSum` over `M + K` into `M` and `offB` over `K`. -/
theorem coeff_sum_split [CoordinateCoefficients] (g : PTm 2) (q F M K x : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffSum g q F (M + K) x ≐
      coeffAdd q F (coeffSum g q F M x) (coeffSum (offB g) q F K (pairT M x)) := by
  ipra_induct K using [subst_coeffSum, subst_coeffAdd, subst_pairT, PTm.subst_add]
  · have h0 : Γ ⊢[PRAAx] coeffSum g q F (M + zero) x ≐ coeffSum g q F M x := by
      ipra_rw [add_zero M] using [subst_coeffSum]
    have hred := coeff_sum_reduced g q F M x hq
    have hz := coeff_sum_zero (Γ := Γ) (offB g) q F (pairT M x)
    exact h0.eqTrans ((coeff_add_zero_of_red q F _ hq hred).eqSymm
      |>.eqTrans (sum_congr q F (.eqRefl _) hz.eqSymm))
  · ipra_step [ih] with [hq] using [subst_coeffSum, subst_coeffAdd, subst_pairT, PTm.subst_add]
    refine Prf.eqTrans (t := coeffSum g (Syn.shift q) (Syn.shift F) (succ (Syn.shift M + var 0)) (Syn.shift x)) ?_ ?_
    · change _ ⊢[PRAAx] coeffSum g (Syn.shift q) (Syn.shift F) (Syn.shift M + succ (var 0)) (Syn.shift x) ≐ _
      ipra_congr (coeffSum g (var 0) (var 1) (var 2) (var 3) : PTm 4) with
        [.eqRefl _, .eqRefl _, add_succ _ (var 0), .eqRefl _] using [subst_coeffSum]
    refine (coeff_sum_succ g _ _ (Syn.shift M + var 0) (Syn.shift x)).eqTrans ?_
    refine (sum_congr (Syn.shift q) (Syn.shift F) ih (.eqRefl _)).eqTrans ?_
    refine (add_assoc_vec (Syn.shift q) (Syn.shift F) _ _ _ hq).eqTrans ?_
    refine sum_congr (Syn.shift q) (Syn.shift F) (.eqRefl _) ?_
    refine (sum_congr (Syn.shift q) (Syn.shift F) (.eqRefl _)
      (inst2_offB_pair g (var 0) (Syn.shift M) (Syn.shift x)).eqSymm).eqTrans ?_
    exact (coeff_sum_succ (offB g) (Syn.shift q) (Syn.shift F) (var 0) (pairT (Syn.shift M) (Syn.shift x))).eqSymm

/-- Sequence encoding the shifted tail `r ↦ entry A (t + r)` of length `I`. -/
def r0Tail (A t I : PTm n) : PTm n :=
  sequence (entry (fstT (var 1)) (sndT (var 1) + var 0)) I (pairT A t)
omit [Coefficients] in
ipra_subst r0Tail [subst_sequence, subst_pairT]

omit [Coefficients] in
/-- Coordinatewise decoding of `r0Tail A t I` at `r < I`. -/
theorem r0_tail_at (A t I r : PTm n) (hr : Γ ⊢[PRAAx] lt r I) :
    Γ ⊢[PRAAx] entry (r0Tail A t I) r ≐ entry A (t + r) := by
  refine (sequence_decode (entry (fstT (var 1)) (sndT (var 1) + var 0)) hr).eqTrans ?_
  simp only [inst2, subst_entry, PTm.subst_add, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact entry_congr (fst_pair A t) (congrAdd (snd_pair A t) (.eqRefl r))

/-- Any vector `A` whose coordinates `< t` vanish modulo `p` equals `X^t · r0Tail A t I` in `R₀`. -/
theorem r0_split_order [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
    (p I S A t : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hI : Γ ⊢[PRAAx] le two I)
    (hord : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶ lt (var 0) (Syn.shift I) ⟶
      dvd (Syn.shift p) (entry (Syn.shift A) (var 0)))) :
    Γ ⊢[PRAAx] coeffScale p I one A ≐
      coeffMul p I zero S (coeffPower p I zero S (basis p I one) t) (r0Tail A t I) := by
  have hp1 := le_trans Common.one_le_two hp
  have hred : Γ ⊢[PRAAx] coeffScale p I one (coeffMul p I zero S (coeffPower p I zero S (basis p I one) t) (r0Tail A t I)) ≐
      coeffMul p I zero S (coeffPower p I zero S (basis p I one) t) (r0Tail A t I) :=
    one_product p I zero S _ _ hp1
  refine (scale_one_eq_of_rem_eq p I A _ (.allI (.impI ?_))).eqTrans hred
  ipra_scope k sh Δ1 shifting [p, I, S, A, t]
  have hk : Δ1 ⊢[PRAAx] lt k I' := Prf.hyp0
  have hp2' : Δ1 ⊢[PRAAx] le two p' := (shift_le_two hp).wk
  have hI2' : Δ1 ⊢[PRAAx] le two I' := (shift_le_two hI).wk
  have hord' : Δ1 ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t') ⟶ lt (var 0) (Syn.shift I') ⟶
      dvd (Syn.shift p') (entry (Syn.shift A') (var 0))) := by
    have hs := hord.shift.wk (ψ := lt k I')
    simp only [Fm.shift, Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_ap2,
      subst_entry, PTm.subst_zero, Syn.subst_var, up_zero, Syn.subst_up_shift] at hs
    exact hs
  have hmul_sh : Syn.shift (coeffMul p I zero S (coeffPower p I zero S (basis p I one) t) (r0Tail A t I)) =
      coeffMul p' I' zero S' (coeffPower p' I' zero S' (basis p' I' one) t') (r0Tail A' t' I') := by
    dsimp only [p', I', S', A', t', sh]
    simp only [Syn.shift, subst_coeffMul, subst_coeffPower, subst_basis, subst_r0Tail,
      PTm.subst_succ, PTm.subst_zero]
  rw [hmul_sh]
  refine .orE (lt_or_le k t') ?_ ?_
  · have hkt : (lt k t' :: Δ1) ⊢[PRAAx] lt k t' := Prf.hyp0
    have hL : (lt k t' :: Δ1) ⊢[PRAAx] rem (entry A' k) p' ≐ zero := by
      have ha := hord'.allE k
      simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_ap2, subst_entry, PTm.subst_zero,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at ha
      exact (ha.wk.impE hkt).impE hk.wk
    have hR := r0_mul_power_coord_zero p' I' S' t' (r0Tail A' t' I') k hp2'.wk hI2'.wk hk.wk hkt
    exact hL.eqTrans hR.eqSymm
  · have htk : (le t' k :: Δ1) ⊢[PRAAx] le t' k := Prf.hyp0
    have hR := r0_mul_power_coord_shift p' I' S' t' (r0Tail A' t' I') k hp2'.wk hI2'.wk hk.wk htk
    have hmt : (le t' k :: Δ1) ⊢[PRAAx] lt (monus k t') I' :=
      lt_of_le_of_lt (le_congr (.eqRefl _) (eq_add_of_le htk).eqSymm (le_add_left (monus k t') t')) hk.wk
    have htail := r0_tail_at A' t' I' (monus k t') hmt
    have hadd_eq : (le t' k :: Δ1) ⊢[PRAAx] t' + monus k t' ≐ k := (eq_add_of_le htk).eqSymm
    have hrem : (le t' k :: Δ1) ⊢[PRAAx] rem (entry (r0Tail A' t' I') (monus k t')) p' ≐ rem (entry A' k) p' :=
      congrAp2 remF (htail.eqTrans (entry_congr (.eqRefl A') hadd_eq)) (.eqRefl p')
    exact (hR.eqTrans hrem).eqSymm

private def r0MulRightArgs (p I S C B : PTm n) : PTm n :=
  pairT (pairT (pairT p I) (pairT S C)) B
omit [Coefficients] in
ipra_subst r0MulRightArgs

private def r0MulRightBody : PTm 2 :=
  coeffMul (fstT (fstT (fstT (var 1)))) (sndT (fstT (fstT (var 1)))) zero (fstT (sndT (fstT (var 1))))
    (sndT (sndT (fstT (var 1))))
    (coeffScale (fstT (fstT (fstT (var 1)))) (sndT (fstT (fstT (var 1))))
      (entry (sndT (var 1)) (var 0))
      (basis (fstT (fstT (fstT (var 1)))) (sndT (fstT (fstT (var 1)))) (var 0)))

private theorem inst2_r0MulRightBody (p I S C B i : PTm n) :
    Γ ⊢[PRAAx] inst2 r0MulRightBody i (r0MulRightArgs p I S C B) ≐
      coeffMul p I zero S C (coeffScale p I (entry B i) (basis p I i)) := by
  unfold inst2 r0MulRightBody
  simp only [subst_coeffMul, subst_coeffScale, subst_basis, subst_entry, subst_fstT, subst_sndT,
    Syn.subst_var, PTm.subst_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hp_eq : Γ ⊢[PRAAx] fstT (fstT (fstT (r0MulRightArgs p I S C B))) ≐ p := by
    unfold r0MulRightArgs
    exact (congrFst (congrFst (fst_pair _ B))).eqTrans ((congrFst (fst_pair _ _)).eqTrans (fst_pair p I))
  have hI_eq : Γ ⊢[PRAAx] sndT (fstT (fstT (r0MulRightArgs p I S C B))) ≐ I := by
    unfold r0MulRightArgs
    exact (congrSnd (congrFst (fst_pair _ B))).eqTrans ((congrSnd (fst_pair _ _)).eqTrans (snd_pair p I))
  have hS_eq : Γ ⊢[PRAAx] fstT (sndT (fstT (r0MulRightArgs p I S C B))) ≐ S := by
    unfold r0MulRightArgs
    exact (congrFst (congrSnd (fst_pair _ B))).eqTrans ((congrFst (snd_pair _ _)).eqTrans (fst_pair S C))
  have hC_eq : Γ ⊢[PRAAx] sndT (sndT (fstT (r0MulRightArgs p I S C B))) ≐ C := by
    unfold r0MulRightArgs
    exact (congrSnd (congrSnd (fst_pair _ B))).eqTrans ((congrSnd (snd_pair _ _)).eqTrans (snd_pair S C))
  have hB_eq : Γ ⊢[PRAAx] sndT (r0MulRightArgs p I S C B) ≐ B := snd_pair _ B
  ipra_congr (coeffMul (var 0) (var 1) zero (var 2) (var 3)
      (coeffScale (var 0) (var 1) (entry (var 4) (var 5)) (basis (var 0) (var 1) (var 5))) : PTm 6)
    with [hp_eq, hI_eq, hS_eq, hC_eq, hB_eq, .eqRefl i] using
    [subst_coeffMul, subst_coeffScale, subst_basis, subst_entry, PTm.subst_zero]

private theorem r0_mul_coord_zero [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
    (p I S B C : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hI : Γ ⊢[PRAAx] le two I) :
    Γ ⊢[PRAAx] rem (entry (coeffMul p I zero S B C) zero) p ≐ rem (entry B zero * entry C zero) p := by
  have hp1 := le_trans Common.one_le_two hp
  have hp_pos := Common.pos_of_one_le hp1
  have hI1 := le_trans Common.one_le_two hI
  have hR0 : Γ ⊢[PRAAx] lt zero (pw p I) := pw_one_le hp1 I
  have h0I : Γ ⊢[PRAAx] lt zero I := lt_of_lt_of_le (le_refl one) hI1
  have hred : Γ ⊢[PRAAx] coeffMul p I zero S B C ≐ coeffMul p I zero S C (coeffScale p I one B) :=
    ((one_product p I zero S B C hp1).eqSymm.eqTrans (coeff_scalar_left p I zero S one B C hp1).eqSymm).eqTrans
      (coeff_mul_comm p I zero S (coeffScale p I one B) C hp1 hI1)
  have hred' : Γ ⊢[PRAAx] coeffMul p I zero S B C ≐
      coeffMul p I zero S C (coeffSum basisSumBody p I I (pairT p (pairT I B))) :=
    hred.eqTrans (mul_pair_congr p I zero S (.eqRefl C) (coordinate_basis_sum p I B hp).eqSymm)
  have hfold : Γ ⊢[PRAAx] coeffMul p I zero S C (coeffSum basisSumBody p I I (pairT p (pairT I B))) ≐
      coeffSum r0MulRightBody p I I (r0MulRightArgs p I S C B) := by
    refine fold_product basisSumBody r0MulRightBody p I zero S C I (pairT p (pairT I B))
      (r0MulRightArgs p I S C B) hp1 (.allI (.impI ?_))
    ipra_scope i sh Δ1 shifting [p, I, S, C, B]
    have h1 : Δ1 ⊢[PRAAx] _ := mul_pair_congr p' I' zero S' (.eqRefl C') (coordinate_basis_at p' I' B' i)
    have h2 := (inst2_r0MulRightBody (Γ := Δ1) p' I' S' C' B' i).eqSymm
    dsimp only [r0MulRightArgs, sh] at h2 ⊢
    rw [shift_zero_tm,
        show Syn.shift (pairT p (pairT I B)) = pairT p' (pairT I' B') by
          simp only [shift_pair_tm]; rfl,
        show Syn.shift (pairT (pairT (pairT p I) (pairT S C)) B) =
            pairT (pairT (pairT p' I') (pairT S' C')) B' by
          simp only [shift_pair_tm]; rfl]
    exact h1.eqTrans h2
  have hlin := coord_functional_linear p I zero hp1 h0I
  let g := funcCompBody coordFuncBody r0MulRightBody
  let x := pairT (r0MulRightArgs p I S C B) zero
  have hsum_step : Γ ⊢[PRAAx] rem (entry (coeffMul p I zero S B C) zero) p ≐ rem (ap2 (sumF g) I x) p := by
    have he := entry_congr (hred'.eqTrans hfold) (.eqRefl zero)
    rw [show entry (coeffSum r0MulRightBody p I I (r0MulRightArgs p I S C B)) zero =
        inst2 coordFuncBody (coeffSum r0MulRightBody p I I (r0MulRightArgs p I S C B)) zero by
          simp only [coordFuncBody, inst2, subst_entry, Syn.subst_var,
            Matrix.cons_val_zero, Matrix.cons_val_one]] at he
    exact (congrAp2 remF he (.eqRefl p)).eqTrans
      (linear_functional_sum_mod_p coordFuncBody r0MulRightBody p I I (r0MulRightArgs p I S C B) zero hp1 hlin)
  have hI_split : Γ ⊢[PRAAx] I ≐ one + pred I :=
    (Common.pos_of_one_le hI1).eqTrans (by ipra_ring)
  have hsplit := (congrAp2 (sumF g) hI_split (.eqRefl x)).eqTrans (sum_split g one (pred I) x)
  have hhead : Γ ⊢[PRAAx] ap2 (sumF g) one x ≐ inst2 g zero x :=
    (sum_succ g zero x).eqTrans ((congrAdd (sum_zero g x) (.eqRefl _)).eqTrans (zero_add _))
  have hhead_val : Γ ⊢[PRAAx] rem (inst2 g zero x) p ≐ rem (entry B zero * entry C zero) p := by
    have hhead1 : Γ ⊢[PRAAx] inst2 g zero x ≐
        entry (coeffMul p I zero S C (coeffScale p I (entry B zero) (basis p I zero))) zero := by
      refine (inst2_funcCompBody coordFuncBody r0MulRightBody zero (r0MulRightArgs p I S C B) zero).eqTrans ?_
      simp only [coordFuncBody, inst2, subst_entry, Syn.subst_var,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact entry_congr (inst2_r0MulRightBody p I S C B zero) (.eqRefl zero)
    refine (congrAp2 remF hhead1 (.eqRefl p)).eqTrans ?_
    · have hu : Γ ⊢[PRAAx] coeffMul p I zero S C (coeffScale p I (entry B zero) (basis p I zero)) ≐
          coeffScale p I (entry B zero) C := by
        refine (coeff_scalar_right p I zero S (entry B zero) C (basis p I zero) hp1 hI1).eqTrans ?_
        refine (scalar_right_congr p I (entry B zero)
          ((mul_pair_congr p I zero S (.eqRefl C) (unit_basis p I zero S hp hI1 hR0).eqSymm).eqTrans
            ((coeff_mul_comm p I zero S C (coeffUnit p I zero S) hp1 hI1).eqTrans
              (monic_unit_action p I zero S C hp hI1 hR0)))).eqTrans ?_
        exact (scale_mul p I (entry B zero) one C hp1).eqTrans
          (scale_scalar_congr p I C (Common.mul_one_right (entry B zero)))
      have hhe := entry_congr hu (.eqRefl zero)
      have hsv : Γ ⊢[PRAAx] entry (coeffScale p I (entry B zero) C) zero ≐ rem (entry B zero * entry C zero) p := by
        rw [CoordinateCoefficients.coordinate_scale]
        exact scalar_vector_at p I (entry B zero) C zero h0I
      exact (congrAp2 remF (hhe.eqTrans hsv) (.eqRefl p)).eqTrans (rem_idem hp1)
  have htail_zero : Γ ⊢[PRAAx] rem (ap2 (sumF (offB g)) (pred I) (pairT one x)) p ≐ zero := by
    have hpt : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (pred I)) ⟶
        rem (inst2 (offB g) (var 0) (Syn.shift (pairT one x))) (Syn.shift p) ≐
        rem (inst2 (zero : PTm 2) (var 0) (Syn.shift zero)) (Syn.shift p)) := by
      refine .allI (.impI ?_)
      ipra_scope u sh Δ1 shifting [p, I, S, B, C, x]
      have hu : Δ1 ⊢[PRAAx] lt u (Syn.shift (pred I)) := Prf.hyp0
      have hI_split' : Δ1 ⊢[PRAAx] I' ≐ one + Syn.shift (pred I) := by
        have hs := hI_split.shift
        rw [shift_eq_fm, shift_add_tm, shift_one_tm] at hs
        exact hs.wk
      have hu_lt : Δ1 ⊢[PRAAx] lt (one + u) I' :=
        lt_congr (.eqRefl _) hI_split'.eqSymm (add_lt_left one hu)
      have hp2' : Δ1 ⊢[PRAAx] le two p' := (shift_le_two hp).wk
      have hp1' := le_trans Common.one_le_two hp2'
      have hI2' : Δ1 ⊢[PRAAx] le two I' := (shift_le_two hI).wk
      have hI1' := le_trans Common.one_le_two hI2'
      have hR0' : Δ1 ⊢[PRAAx] lt zero (pw p' I') := pw_one_le hp1' I'
      have h0I' : Δ1 ⊢[PRAAx] lt zero I' := lt_of_lt_of_le (le_refl one) hI1'
      have heval : Δ1 ⊢[PRAAx] inst2 (offB g) u (Syn.shift (pairT one x)) ≐
          entry (coeffScale p' I' (entry B' (one + u))
            (coeffMul p' I' zero S' (coeffPower p' I' zero S' (basis p' I' one) (one + u)) C')) zero := by
        have hsh : Syn.shift (pairT one x) = pairT one x' := by simp only [shift_pair_tm, shift_one_tm]; rfl
        rw [hsh, inst2_offB g u (pairT one x')]
        refine (congrInst2 g (congrAdd (fst_pair one x') (.eqRefl u)) (snd_pair one x')).eqTrans ?_
        have hx' : x' = pairT (r0MulRightArgs p' I' S' C' B') zero := by
          dsimp only [x', x, sh]; simp only [shift_pair_tm, shift_zero_tm, r0MulRightArgs]; rfl
        rw [hx']
        refine (inst2_funcCompBody coordFuncBody r0MulRightBody (one + u) _ zero).eqTrans ?_
        simp only [coordFuncBody, inst2, subst_entry, Syn.subst_var,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        refine entry_congr ((inst2_r0MulRightBody p' I' S' C' B' (one + u)).eqTrans ?_) (.eqRefl zero)
        refine (coeff_scalar_right p' I' zero S' _ C' _ hp1' hI1').eqTrans (scalar_right_congr p' I' _ ?_)
        refine (mul_pair_congr p' I' zero S' (.eqRefl C')
          (generator_power p' I' zero S' (one + u) hp2' hI2' hR0' hu_lt).eqSymm).eqTrans ?_
        exact coeff_mul_comm p' I' zero S' C' _ hp1' hI1'
      have hz := r0_mul_power_coord_zero p' I' S' (one + u) C' zero hp2' hI2' h0I'
        (lt_of_lt_of_le (le_refl one) (le_add_right one u))
      have hsc_e : Δ1 ⊢[PRAAx] rem (entry (coeffScale p' I' (entry B' (one + u))
          (coeffMul p' I' zero S' (coeffPower p' I' zero S' (basis p' I' one) (one + u)) C')) zero) p' ≐ zero := by
        rw [CoordinateCoefficients.coordinate_scale]
        refine (congrAp2 remF (scalar_vector_at p' I' _ _ zero h0I') (.eqRefl p')).eqTrans ?_
        refine (rem_idem hp1').eqTrans ?_
        refine (rem_mul_congr_both (Common.pos_of_one_le hp1') (.eqRefl _)
          (hz.eqTrans (rem_zero p').eqSymm)).eqTrans ?_
        exact (congrAp2 remF (mul_zero _) (.eqRefl p')).eqTrans (rem_zero p')
      have hR : Δ1 ⊢[PRAAx] rem (inst2 (zero : PTm 2) u (Syn.shift zero)) p' ≐ zero := by
        simp only [inst2, PTm.subst_zero]; exact rem_zero p'
      exact (congrAp2 remF heval (.eqRefl p')).eqTrans (hsc_e.eqTrans hR.eqSymm)
    exact (sum_congr_mod _ (zero : PTm 2) hp_pos hpt).eqTrans
      ((congrAp2 remF (sum_const_zero (pred I) zero) (.eqRefl p)).eqTrans (rem_zero p))
  refine hsum_step.eqTrans ?_
  refine (congrAp2 remF (hsplit.eqTrans (congrAdd hhead (.eqRefl _))) (.eqRefl p)).eqTrans ?_
  exact (rem_add_congr hp_pos hhead_val (htail_zero.eqTrans (rem_zero p).eqSymm)).eqTrans
    (congrAp2 remF (add_zero _) (.eqRefl p))

private theorem r0_pow_coord_zero [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
    (p I S B m : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hI : Γ ⊢[PRAAx] le two I) :
    Γ ⊢[PRAAx] rem (entry (coeffPower p I zero S B m) zero) p ≐ rem (pw (entry B zero) m) p := by
  ipra_induct m using [subst_ap2, subst_entry, subst_coeffPower, pw, PTm.subst_zero]
  · have hp1 := le_trans Common.one_le_two hp
    have hI1 := le_trans Common.one_le_two hI
    have hR0 : Γ ⊢[PRAAx] lt zero (pw p I) := pw_one_le hp1 I
    have hc := (coord_zero_on_unit p I zero S hp hI1 hR0).andE₁
    have hL := entry_congr (Γ := Γ) (coeff_power_zero p I zero S B) (.eqRefl zero)
    exact congrAp2 remF (hL.eqTrans (hc.eqTrans (pw_zero (entry B zero)).eqSymm)) (.eqRefl p)
  · ipra_step [ih] with [hp, hI] using [subst_ap2, subst_entry, subst_coeffPower, pw, PTm.subst_zero]
    have hp1 := le_trans Common.one_le_two hp
    refine (congrAp2 remF (entry_congr (coeff_power_succ _ _ _ _ _ _) (.eqRefl zero)) (.eqRefl _)).eqTrans ?_
    refine (r0_mul_coord_zero _ _ _ _ _ hp hI).eqTrans ?_
    refine (rem_mul_congr_both (Common.pos_of_one_le hp1) ih (.eqRefl _)).eqTrans ?_
    exact congrAp2 remF (pw_succ (entry (Syn.shift B) zero) (var 0)).eqSymm (.eqRefl _)

private theorem coeff_power_scale_one (q F R S A m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] coeffPower q F R S (coeffScale q F one A) m ≐ coeffPower q F R S A m := by
  ipra_induct m using [subst_coeffPower, subst_coeffScale]
  · exact (coeff_power_zero q F R S _).eqTrans (coeff_power_zero q F R S _).eqSymm
  · ipra_step [ih] with [hq, hF] using [subst_coeffPower, subst_coeffScale]
    refine (coeff_power_succ _ _ _ _ _ _).eqTrans ?_
    refine ((mul_pair_congr _ _ _ _ ih (.eqRefl _)).eqTrans
      ((coeff_scalar_right _ _ _ _ one _ _ hq hF).eqTrans (one_product _ _ _ _ _ _ hq))).eqTrans ?_
    exact (coeff_power_succ _ _ _ _ _ _).eqSymm

theorem r0_single_form_factor [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
    (p I S a Lu Lv s t : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hI : Γ ⊢[PRAAx] le two I)
    (hord_a : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift s) ⟶ lt (var 0) (Syn.shift I) ⟶
      dvd (Syn.shift p) (entry (Syn.shift a) (var 0))))
    (hord_u : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶ lt (var 0) (Syn.shift I) ⟶
      dvd (Syn.shift p) (entry (Syn.shift Lu) (var 0))))
    (hord_v : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶ lt (var 0) (Syn.shift I) ⟶
      dvd (Syn.shift p) (entry (Syn.shift Lv) (var 0)))) :
    let X := basis p I one
    let M := coeffMul p I zero S a (coeffMul p I zero S (coeffPower p I zero S Lu p) Lv)
    let tail := coeffMul p I zero S (r0Tail a s I)
      (coeffMul p I zero S (coeffPower p I zero S (r0Tail Lu t I) p) (r0Tail Lv t I))
    Γ ⊢[PRAAx] M ≐ coeffMul p I zero S (coeffPower p I zero S X (s + (p + one) * t)) tail := by
  intro X M tail
  have hp1 := le_trans Common.one_le_two hp
  have hI1 := le_trans Common.one_le_two hI
  have hR0 : Γ ⊢[PRAAx] lt zero (pw p I) := pw_one_le hp1 I
  have ha_sp := r0_split_order p I S a s hp hI hord_a
  have hu_sp := r0_split_order p I S Lu t hp hI hord_u
  have hv_sp := r0_split_order p I S Lv t hp hI hord_v
  have ha_red : Γ ⊢[PRAAx] M ≐
      coeffMul p I zero S (coeffScale p I one a)
        (coeffMul p I zero S (coeffPower p I zero S (coeffScale p I one Lu) p)
          (coeffScale p I one Lv)) := by
    have hM1 : Γ ⊢[PRAAx] M ≐ coeffMul p I zero S (coeffScale p I one a)
        (coeffMul p I zero S (coeffPower p I zero S Lu p) Lv) :=
      (one_product p I zero S a _ hp1).eqSymm.eqTrans (coeff_scalar_left p I zero S one a _ hp1).eqSymm
    have hM2 : Γ ⊢[PRAAx] coeffMul p I zero S (coeffPower p I zero S Lu p) Lv ≐
        coeffMul p I zero S (coeffPower p I zero S (coeffScale p I one Lu) p) (coeffScale p I one Lv) := by
      refine (one_product p I zero S _ Lv hp1).eqSymm.eqTrans ?_
      refine (coeff_scalar_right p I zero S one _ Lv hp1 hI1).eqSymm.eqTrans ?_
      exact mul_pair_congr p I zero S (coeff_power_scale_one p I zero S Lu p hp1 hI1).eqSymm (.eqRefl _)
    exact hM1.eqTrans (mul_pair_congr p I zero S (.eqRefl _) hM2)
  have hu_pow : Γ ⊢[PRAAx] coeffPower p I zero S (coeffScale p I one Lu) p ≐
      coeffMul p I zero S (coeffPower p I zero S X (t * p)) (coeffPower p I zero S (r0Tail Lu t I) p) := by
    refine (coeff_power_congr p I zero S hu_sp (.eqRefl p)).eqTrans ?_
    refine (coeff_power_product p I zero S (coeffPower p I zero S X t) (r0Tail Lu t I) p hp hI1 hR0).eqTrans ?_
    exact mul_pair_congr p I zero S (coeff_power_mul p I zero S X t p hp hI1 hR0).eqSymm (.eqRefl _)
  have hsub := ha_red.eqTrans (mul_pair_congr p I zero S ha_sp (mul_pair_congr p I zero S hu_pow hv_sp))
  let a' := r0Tail a s I
  let u' := r0Tail Lu t I
  let v' := r0Tail Lv t I
  have hgrp2 : Γ ⊢[PRAAx] coeffMul p I zero S
      (coeffMul p I zero S (coeffPower p I zero S X (t * p)) (coeffPower p I zero S u' p))
      (coeffMul p I zero S (coeffPower p I zero S X t) v') ≐
      coeffMul p I zero S (coeffPower p I zero S X (t * p + t))
        (coeffMul p I zero S (coeffPower p I zero S u' p) v') := by
    have hL1 : Γ ⊢[PRAAx] coeffMul p I zero S
        (coeffMul p I zero S (coeffPower p I zero S X (t * p)) (coeffPower p I zero S u' p))
        (coeffMul p I zero S (coeffPower p I zero S X t) v') ≐
        coeffMul p I zero S (coeffPower p I zero S X (t * p))
          (coeffMul p I zero S (coeffPower p I zero S u' p)
            (coeffMul p I zero S (coeffPower p I zero S X t) v')) :=
      coeff_mul_assoc p I zero S _ _ _ hp hI1 hR0
    have hmid : Γ ⊢[PRAAx] coeffMul p I zero S (coeffPower p I zero S u' p)
        (coeffMul p I zero S (coeffPower p I zero S X t) v') ≐
        coeffMul p I zero S (coeffPower p I zero S X t)
          (coeffMul p I zero S (coeffPower p I zero S u' p) v') := by
      refine (coeff_mul_assoc p I zero S _ _ v' hp hI1 hR0).eqSymm.eqTrans ?_
      refine (mul_pair_congr p I zero S (coeff_mul_comm p I zero S _ _ hp1 hI1) (.eqRefl v')).eqTrans ?_
      exact coeff_mul_assoc p I zero S _ _ v' hp hI1 hR0
    refine hL1.eqTrans ((mul_pair_congr p I zero S (.eqRefl _) hmid).eqTrans ?_)
    refine (coeff_mul_assoc p I zero S (coeffPower p I zero S X (t * p)) (coeffPower p I zero S X t) _
      hp hI1 hR0).eqSymm.eqTrans ?_
    exact mul_pair_congr p I zero S (coeff_power_add p I zero S X (t * p) t hp hI1 hR0).eqSymm (.eqRefl _)
  have houter : Γ ⊢[PRAAx] coeffMul p I zero S (coeffMul p I zero S (coeffPower p I zero S X s) a')
      (coeffMul p I zero S (coeffPower p I zero S X (t * p + t))
        (coeffMul p I zero S (coeffPower p I zero S u' p) v')) ≐
      coeffMul p I zero S (coeffPower p I zero S X (s + (t * p + t))) tail := by
    refine (coeff_mul_assoc p I zero S _ a' _ hp hI1 hR0).eqTrans ?_
    have hmid : Γ ⊢[PRAAx] coeffMul p I zero S a'
        (coeffMul p I zero S (coeffPower p I zero S X (t * p + t))
          (coeffMul p I zero S (coeffPower p I zero S u' p) v')) ≐
        coeffMul p I zero S (coeffPower p I zero S X (t * p + t)) tail := by
      refine (coeff_mul_assoc p I zero S a' _ _ hp hI1 hR0).eqSymm.eqTrans ?_
      refine (mul_pair_congr p I zero S (coeff_mul_comm p I zero S a' _ hp1 hI1) (.eqRefl _)).eqTrans ?_
      exact coeff_mul_assoc p I zero S _ a' _ hp hI1 hR0
    refine (mul_pair_congr p I zero S (.eqRefl _) hmid).eqTrans ?_
    refine (coeff_mul_assoc p I zero S (coeffPower p I zero S X s) (coeffPower p I zero S X (t * p + t)) tail
      hp hI1 hR0).eqSymm.eqTrans ?_
    exact mul_pair_congr p I zero S
      (coeff_power_add p I zero S X s (t * p + t) hp hI1 hR0).eqSymm (.eqRefl tail)
  have hexp : Γ ⊢[PRAAx] s + (t * p + t) ≐ s + (p + one) * t := by ipra_ring
  exact hsub.eqTrans ((mul_pair_congr p I zero S (.eqRefl _) hgrp2).eqTrans
    (houter.eqTrans (mul_pair_congr p I zero S (coeff_power_congr p I zero S (.eqRefl X) hexp) (.eqRefl tail))))

/-- Every coordinate strictly below `s + (p + 1) * t` of `a · L_u^p · L_v` in `R₀` vanishes modulo `p`. -/
theorem r0_single_form_below_zero [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
    (p I S a Lu Lv s t j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hI : Γ ⊢[PRAAx] le two I)
    (hord_a : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift s) ⟶ lt (var 0) (Syn.shift I) ⟶
      dvd (Syn.shift p) (entry (Syn.shift a) (var 0))))
    (hord_u : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶ lt (var 0) (Syn.shift I) ⟶
      dvd (Syn.shift p) (entry (Syn.shift Lu) (var 0))))
    (hord_v : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶ lt (var 0) (Syn.shift I) ⟶
      dvd (Syn.shift p) (entry (Syn.shift Lv) (var 0))))
    (hjI : Γ ⊢[PRAAx] lt j I) (hjk : Γ ⊢[PRAAx] lt j (s + (p + one) * t)) :
    Γ ⊢[PRAAx] dvd p (entry (coeffMul p I zero S a (coeffMul p I zero S (coeffPower p I zero S Lu p) Lv)) j) := by
  have hp2 := hp.andE₁
  let tail := coeffMul p I zero S (r0Tail a s I)
    (coeffMul p I zero S (coeffPower p I zero S (r0Tail Lu t I) p) (r0Tail Lv t I))
  have hfac := r0_single_form_factor p I S a Lu Lv s t hp2 hI hord_a hord_u hord_v
  have hz := r0_mul_power_coord_zero p I S (s + (p + one) * t) tail j hp2 hI hjI hjk
  exact (congrAp2 remF (entry_congr hfac (.eqRefl j)) (.eqRefl p)).eqTrans hz

/-- Leading nonzero coordinate formula for `a · L_u^p · L_v` in `R₀` at `k = s + (p + 1) * t < I`. -/
theorem r0_single_form_leading_coord [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
    (p I S a Lu Lv s t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hI : Γ ⊢[PRAAx] le two I)
    (hord_a : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift s) ⟶ lt (var 0) (Syn.shift I) ⟶
      dvd (Syn.shift p) (entry (Syn.shift a) (var 0))))
    (hord_u : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶ lt (var 0) (Syn.shift I) ⟶
      dvd (Syn.shift p) (entry (Syn.shift Lu) (var 0))))
    (hord_v : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶ lt (var 0) (Syn.shift I) ⟶
      dvd (Syn.shift p) (entry (Syn.shift Lv) (var 0))))
    (hkI : Γ ⊢[PRAAx] lt (s + (p + one) * t) I) :
    let k := s + (p + one) * t
    Γ ⊢[PRAAx] rem (entry (coeffMul p I zero S a (coeffMul p I zero S (coeffPower p I zero S Lu p) Lv)) k) p ≐
      rem (entry a s * entry Lu t * entry Lv t) p := by
  intro k
  have hp2 := hp.andE₁
  have hp1 := le_trans Common.one_le_two hp2
  have hp_pos := Common.pos_of_one_le hp1
  let tail := coeffMul p I zero S (r0Tail a s I)
    (coeffMul p I zero S (coeffPower p I zero S (r0Tail Lu t I) p) (r0Tail Lv t I))
  have hfac := r0_single_form_factor p I S a Lu Lv s t hp2 hI hord_a hord_u hord_v
  have hsh := r0_mul_power_coord_shift p I S k tail k hp2 hI hkI (le_refl k)
  let a' := r0Tail a s I
  let u' := r0Tail Lu t I
  let v' := r0Tail Lv t I
  have hkk : Γ ⊢[PRAAx] monus k k ≐ zero := monus_self k
  have hstep1 : Γ ⊢[PRAAx] rem (entry (coeffMul p I zero S a (coeffMul p I zero S (coeffPower p I zero S Lu p) Lv)) k) p ≐
      rem (entry (coeffMul p I zero S a' (coeffMul p I zero S (coeffPower p I zero S u' p) v')) zero) p :=
    (congrAp2 remF (entry_congr hfac (.eqRefl k)) (.eqRefl p)).eqTrans
      (hsh.eqTrans (congrAp2 remF (entry_congr (.eqRefl _) hkk) (.eqRefl p)))
  have hmul1 := r0_mul_coord_zero p I S a' (coeffMul p I zero S (coeffPower p I zero S u' p) v') hp2 hI
  have hmul2 := r0_mul_coord_zero p I S (coeffPower p I zero S u' p) v' hp2 hI
  have hpow := r0_pow_coord_zero p I S u' p hp2 hI
  have hferm := fermat_at hp (entry u' zero)
  have h0I : Γ ⊢[PRAAx] lt zero I := lt_of_lt_of_le (le_refl one) (le_trans Common.one_le_two hI)
  have ha0 : Γ ⊢[PRAAx] entry a' zero ≐ entry a s :=
    (r0_tail_at a s I zero h0I).eqTrans (entry_congr (.eqRefl a) (add_zero s))
  have hu0 : Γ ⊢[PRAAx] entry u' zero ≐ entry Lu t :=
    (r0_tail_at Lu t I zero h0I).eqTrans (entry_congr (.eqRefl Lu) (add_zero t))
  have hv0 : Γ ⊢[PRAAx] entry v' zero ≐ entry Lv t :=
    (r0_tail_at Lv t I zero h0I).eqTrans (entry_congr (.eqRefl Lv) (add_zero t))
  have hcomb : Γ ⊢[PRAAx] rem (entry a' zero * entry (coeffMul p I zero S (coeffPower p I zero S u' p) v') zero) p ≐
      rem (entry a s * entry Lu t * entry Lv t) p := by
    refine (rem_mul_congr_both hp_pos (congrAp2 remF ha0 (.eqRefl p))
      (hmul2.eqTrans (rem_mul_congr_both hp_pos (hpow.eqTrans (hferm.eqTrans (congrAp2 remF hu0 (.eqRefl p))))
        (congrAp2 remF hv0 (.eqRefl p))))).eqTrans ?_
    exact congrAp2 remF (by ipra_ring : Γ ⊢[PRAAx] entry a s * (entry Lu t * entry Lv t) ≐
      entry a s * entry Lu t * entry Lv t) (.eqRefl p)
  exact hstep1.eqTrans (hmul1.eqTrans hcomb)

omit [Coefficients] in
/-- Primes `p, H` satisfying `p ∤ H` and `H ∤ (p - 1)` force `3 ≤ H`. -/
theorem prime_ge_three_of_obstruction (p H : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hH : Γ ⊢[PRAAx] prime H)
    (ndpH : Γ ⊢[PRAAx] neg (dvd p H)) (ndHp : Γ ⊢[PRAAx] neg (dvd H (pred p))) :
    Γ ⊢[PRAAx] le three H := by
  refine .orE (lt_or_eq_of_le hH.andE₁) ?_ ?_
  · exact Prf.hyp0
  · have hH2 : ((two ≐ H) :: Γ) ⊢[PRAAx] H ≐ two := Prf.hyp0.eqSymm
    have hp_ne2 : ((two ≐ H) :: Γ) ⊢[PRAAx] neg (two ≐ p) := by
      refine .impI ?_
      have hdvd : ((two ≐ p) :: (two ≐ H) :: Γ) ⊢[PRAAx] dvd p H := by
        have hrem := rem_self_zero (Γ := ((two ≐ p) :: (two ≐ H) :: Γ)) p (le_trans Common.one_le_two hp.andE₁.wk.wk)
        exact (congrAp2 remF (Prf.hyp0.eqSymm.eqTrans hH2.wk.eqSymm) (.eqRefl p)).eqSymm.eqTrans hrem
      exact ndpH.wk.wk.impE hdvd
    have hp3 : ((two ≐ H) :: Γ) ⊢[PRAAx] lt two p :=
      .orE (lt_or_eq_of_le hp.andE₁.wk) Prf.hyp0 (.botE _ (hp_ne2.wk.impE Prf.hyp0))
    have hndvd2p : ((two ≐ H) :: Γ) ⊢[PRAAx] neg (dvd two p) := by
      have hall := hp.andE₂.wk (ψ := two ≐ H)
      have hi := hall.allE two
      simp only [neg, dvd, Fm.subst_imp, Fm.subst_bot, Fm.subst_eq, subst_le, subst_lt, subst_ap2,
        PTm.subst_succ, PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at hi
      exact (hi.impE (le_refl two)).impE hp3
    have hdiv := div_mod_at (x := p) (Common.pos_of_one_le (Common.one_le_two : ((two ≐ H) :: Γ) ⊢[PRAAx] le one two))
    refine .botE _ (.orE (zero_or_succ (rem p two)) ?_ ?_)
    · exact hndvd2p.wk.impE Prf.hyp0
    · let Γr := (rem p two ≐ succ (pred (rem p two))) :: (two ≐ H) :: Γ
      have hrem1 : Γr ⊢[PRAAx] rem p two ≐ one := by
        have hlt2 : Γr ⊢[PRAAx] lt (succ (pred (rem p two))) two := lt_congr Prf.hyp0 (.eqRefl two) hdiv.andE₂.wk
        have hle0 : Γr ⊢[PRAAx] le (pred (rem p two)) zero :=
          Order.le_of_lt_succ (Order.le_of_lt_succ hlt2)
        have hpred0 : Γr ⊢[PRAAx] pred (rem p two) ≐ zero := le_antisymm hle0 (zero_le _)
        exact Prf.hyp0.eqTrans (congrSucc hpred0)
      have hp_form : Γr ⊢[PRAAx] p ≐ succ (two * quo p two) :=
        hdiv.andE₁.wk.eqTrans ((congrAdd (.eqRefl _) hrem1).eqTrans (succ_eq_add_one _).eqSymm)
      have hpred_p : Γr ⊢[PRAAx] pred p ≐ two * quo p two :=
        (congrPred hp_form).eqTrans (pred_succ (two * quo p two))
      have hdvd_pred : Γr ⊢[PRAAx] dvd two (pred p) :=
        (congrAp2 remF hpred_p (.eqRefl two)).eqTrans
          ((div_mod_unique_at (.eqRefl two) (by ipra_ring : Γr ⊢[PRAAx] two * quo p two ≐ two * quo p two + zero)
            (Order.lt_succ_of_le (zero_le one))).andE₂)
      have hdvdH : Γr ⊢[PRAAx] dvd H (pred p) :=
        (congrAp2 remF (.eqRefl (pred p)) hH2.wk).eqTrans hdvd_pred
      exact ndHp.wk.wk.impE hdvdH

omit [Coefficients] in
private theorem neg_dvd_symm_of_primes (p H : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hH : Γ ⊢[PRAAx] prime H)
    (ndpH : Γ ⊢[PRAAx] neg (dvd p H)) :
    Γ ⊢[PRAAx] neg (dvd H p) := by
  refine .impI ?_
  have hd : (dvd H p :: Γ) ⊢[PRAAx] dvd H p := Prf.hyp0
  refine .orE (lt_or_le H p) ?_ ?_
  · have hall := (hp.andE₂.wk (ψ := dvd H p)).wk (ψ := lt H p)
    have hi := hall.allE H
    simp only [neg, dvd, Fm.subst_imp, Fm.subst_bot, Fm.subst_eq, subst_le, subst_lt, subst_ap2,
      PTm.subst_succ, PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at hi
    exact ((hi.impE hH.andE₁.wk.wk).impE Prf.hyp0).impE hd.wk
  · refine .orE (lt_or_eq_of_le (Prf.hyp0 : (le p H :: dvd H p :: Γ) ⊢[PRAAx] le p H)) ?_ ?_
    · let Γlt := lt p H :: le p H :: dvd H p :: Γ
      have hH_pos : Γlt ⊢[PRAAx] H ≐ succ (pred H) :=
        Common.pos_of_one_le (le_trans Common.one_le_two hH.andE₁.wk.wk.wk)
      have hrem_p : Γlt ⊢[PRAAx] rem p H ≐ p := (Division.div_mod_of_lt hH_pos Prf.hyp0).andE₂
      have hp0 : Γlt ⊢[PRAAx] p ≐ zero := hrem_p.eqSymm.eqTrans hd.wk.wk
      exact succ_ne_zero ((Common.pos_of_one_le (le_trans Common.one_le_two hp.andE₁.wk.wk.wk)).eqSymm.eqTrans hp0)
    · let Γeq := (p ≐ H) :: le p H :: dvd H p :: Γ
      have hrem_self : Γeq ⊢[PRAAx] rem p p ≐ zero :=
        rem_self_zero p (le_trans Common.one_le_two hp.andE₁.wk.wk.wk)
      have hdvd_pH : Γeq ⊢[PRAAx] dvd p H := (congrAp2 remF Prf.hyp0.eqSymm (.eqRefl p)).eqTrans hrem_self
      exact ndpH.wk.wk.wk.impE hdvd_pH

omit [Coefficients] in
private theorem exists_nonzero_pair_sum_mod (H r₀ : PTm n)
    (hH : Γ ⊢[PRAAx] le three H) (hr₀ : Γ ⊢[PRAAx] lt r₀ H) :
    Γ ⊢[PRAAx] Fm.ex (Fm.ex (
      le one (var 1) ⋏ lt (var 1) (Syn.shift (Syn.shift H)) ⋏
      le one (var 0) ⋏ lt (var 0) (Syn.shift (Syn.shift H)) ⋏
      rem (var 1 + var 0) (Syn.shift (Syn.shift H)) ≐ Syn.shift (Syn.shift r₀))) := by
  have hH2 : Γ ⊢[PRAAx] le two H := le_trans (le_succ_self two) hH
  have hH1 : Γ ⊢[PRAAx] le one H := le_trans Common.one_le_two hH2
  have hH_pos := Common.pos_of_one_le hH1
  have h1H : Γ ⊢[PRAAx] lt one H := hH2
  have h2H : Γ ⊢[PRAAx] lt two H := hH
  have h1_predH : Γ ⊢[PRAAx] le one (pred H) :=
    Order.le_of_lt_succ (lt_congr (.eqRefl one) hH_pos hH2)
  have hpredH_lt : Γ ⊢[PRAAx] lt (pred H) H :=
    le_congr hH_pos (.eqRefl H) (le_refl H)
  refine .orE (zero_or_succ r₀) ?_ ?_
  · let Γ0 := (r₀ ≐ zero) :: Γ
    have hsum : Γ0 ⊢[PRAAx] one + pred H ≐ H :=
      (by ipra_ring : Γ0 ⊢[PRAAx] one + pred H ≐ succ (pred H)).eqTrans hH_pos.eqSymm.wk
    have hrem : Γ0 ⊢[PRAAx] rem (one + pred H) H ≐ r₀ :=
      (congrAp2 remF hsum (.eqRefl H)).eqTrans ((rem_self_zero H hH1.wk).eqTrans Prf.hyp0.eqSymm)
    refine Prf.exI (one : PTm n) ?_
    simp only [Fm.subst_ex, Fm.subst_and, Fm.subst_eq, subst_le, subst_lt, subst_ap2,
      PTm.subst_add, PTm.subst_succ, PTm.subst_zero, Syn.subst_var, fin1_eq, up_zero, up_succ,
      Syn.inst_zero, Syn.subst_inst_shift, Syn.subst_up_shift]
    refine Prf.exI (pred H : PTm n) ?_
    simp only [Fm.subst_and, Fm.subst_eq, subst_le, subst_lt, subst_ap2,
      PTm.subst_add, PTm.subst_succ, PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
    exact .andI (le_refl one) (.andI h1H.wk (.andI h1_predH.wk (.andI hpredH_lt.wk hrem)))
  · refine .orE (zero_or_succ (pred r₀)) ?_ ?_
    · let Γ1 := (pred r₀ ≐ zero) :: (r₀ ≐ succ (pred r₀)) :: Γ
      have hr₀_1 : Γ1 ⊢[PRAAx] r₀ ≐ one := Prf.hyp1.eqTrans (congrSucc Prf.hyp0)
      have hsum : Γ1 ⊢[PRAAx] two + pred H ≐ H * one + one :=
        (by ipra_ring : Γ1 ⊢[PRAAx] two + pred H ≐ succ (pred H) + one).eqTrans
          ((congrAdd hH_pos.eqSymm.wk.wk (.eqRefl one)).eqTrans (by ipra_ring))
      have hrem : Γ1 ⊢[PRAAx] rem (two + pred H) H ≐ r₀ :=
        (div_mod_unique_at hH_pos.wk.wk hsum h1H.wk.wk).andE₂.eqTrans hr₀_1.eqSymm
      refine Prf.exI (two : PTm n) ?_
      simp only [Fm.subst_ex, Fm.subst_and, Fm.subst_eq, subst_le, subst_lt, subst_ap2,
        PTm.subst_add, PTm.subst_succ, PTm.subst_zero, Syn.subst_var, fin1_eq, up_zero, up_succ,
        Syn.inst_zero, Syn.subst_inst_shift, Syn.subst_up_shift]
      refine Prf.exI (pred H : PTm n) ?_
      simp only [Fm.subst_and, Fm.subst_eq, subst_le, subst_lt, subst_ap2,
        PTm.subst_add, PTm.subst_succ, PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      exact .andI (Common.one_le_two) (.andI h2H.wk.wk (.andI h1_predH.wk.wk (.andI hpredH_lt.wk.wk hrem)))
    · let Γ2 := (pred r₀ ≐ succ (pred (pred r₀))) :: (r₀ ≐ succ (pred r₀)) :: Γ
      have h1_pred : Γ2 ⊢[PRAAx] le one (pred r₀) :=
        le_congr (.eqRefl one) Prf.hyp0.eqSymm (Order.lt_succ_of_le (zero_le _))
      have hpred_lt_r : Γ2 ⊢[PRAAx] lt (pred r₀) r₀ :=
        le_congr Prf.hyp1 (.eqRefl r₀) (le_refl r₀)
      have hpred_lt_H : Γ2 ⊢[PRAAx] lt (pred r₀) H := lt_of_lt_of_le hpred_lt_r (le_of_lt hr₀.wk.wk)
      have hsum : Γ2 ⊢[PRAAx] one + pred r₀ ≐ r₀ :=
        (by ipra_ring : Γ2 ⊢[PRAAx] one + pred r₀ ≐ succ (pred r₀)).eqTrans Prf.hyp1.eqSymm
      have hrem : Γ2 ⊢[PRAAx] rem (one + pred r₀) H ≐ r₀ :=
        (congrAp2 remF hsum (.eqRefl H)).eqTrans
          ((Division.div_mod_of_lt hH_pos.wk.wk hr₀.wk.wk).andE₂)
      refine Prf.exI (one : PTm n) ?_
      simp only [Fm.subst_ex, Fm.subst_and, Fm.subst_eq, subst_le, subst_lt, subst_ap2,
        PTm.subst_add, PTm.subst_succ, PTm.subst_zero, Syn.subst_var, fin1_eq, up_zero, up_succ,
        Syn.inst_zero, Syn.subst_inst_shift, Syn.subst_up_shift]
      refine Prf.exI (pred r₀ : PTm n) ?_
      simp only [Fm.subst_and, Fm.subst_eq, subst_le, subst_lt, subst_ap2,
        PTm.subst_add, PTm.subst_succ, PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      exact .andI (le_refl one) (.andI h1H.wk.wk (.andI h1_pred (.andI hpred_lt_H hrem)))

private def nzCoordBody : PTm 2 :=
  monus one (rem (entry (fstT (var 1)) (var 0)) (sndT (var 1)))

omit [Coefficients] in
private theorem nzCoordBody_zero_iff (a p i : PTm n) :
    ((Γ ⊢[PRAAx] inst2 nzCoordBody i (pairT a p) ≐ zero) → (Γ ⊢[PRAAx] neg (dvd p (entry a i)))) ∧
    ((Γ ⊢[PRAAx] neg (inst2 nzCoordBody i (pairT a p) ≐ zero)) → (Γ ⊢[PRAAx] dvd p (entry a i))) := by
  have hev : Γ ⊢[PRAAx] inst2 nzCoordBody i (pairT a p) ≐ monus one (rem (entry a i) p) := by
    simp only [nzCoordBody, inst2, PTm.subst_monus, PTm.subst_succ, PTm.subst_zero, subst_ap2,
      subst_entry, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact congrMonus (.eqRefl one) (congrAp2 remF (entry_congr (fst_pair a p) (.eqRefl i)) (snd_pair a p))
  refine ⟨fun hz => .impI ?_, fun hne => ?_⟩
  · have hm : ((dvd p (entry a i)) :: Γ) ⊢[PRAAx] monus one zero ≐ zero :=
      (congrMonus (.eqRefl one) Prf.hyp0.eqSymm).eqTrans (hev.wk.eqSymm.eqTrans hz.wk)
    exact succ_ne_zero (a := zero) ((monus_zero one).eqSymm.eqTrans hm)
  · refine .orE (zero_or_succ (rem (entry a i) p)) Prf.hyp0 ?_
    have hz' : ((rem (entry a i) p ≐ succ (pred (rem (entry a i) p))) :: Γ) ⊢[PRAAx]
        monus one (rem (entry a i) p) ≐ zero :=
      (congrMonus (.eqRefl one) Prf.hyp0).eqTrans ((succ_monus_succ zero _).eqTrans (zero_monus _))
    exact .botE _ (hne.wk.impE (hev.wk.eqTrans hz'))

private def rowSumBody : PTm 2 :=
  rem (entry (entry (fstT (fstT (var 1))) (succ (var 0))) (sndT (var 1))) (sndT (fstT (var 1)))

omit [Coefficients] in
private theorem inst2_rowSumBody (L_seq p i u : PTm n) :
    Γ ⊢[PRAAx] inst2 rowSumBody u (pairT (pairT L_seq p) i) ≐ rem (entry (entry L_seq (succ u)) i) p := by
  simp only [rowSumBody, inst2, subst_ap2, subst_entry, subst_fstT, subst_sndT, PTm.subst_succ,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrAp2 remF (entry_congr (entry_congr
    ((congrFst (fst_pair _ i)).eqTrans (fst_pair L_seq p)) (.eqRefl (succ u))) (snd_pair _ i))
    ((congrSnd (fst_pair _ i)).eqTrans (snd_pair L_seq p))

private def nzRowBody : PTm 2 :=
  monus one (ap2 (sumF rowSumBody) (pred (sndT (var 1))) (pairT (fstT (var 1)) (var 0)))

omit [Coefficients] in
private theorem nzRowBody_eq (L_seq p H i : PTm n) :
    Γ ⊢[PRAAx] inst2 nzRowBody i (pairT (pairT L_seq p) H) ≐
      monus one (ap2 (sumF rowSumBody) (pred H) (pairT (pairT L_seq p) i)) := by
  simp only [nzRowBody, inst2, PTm.subst_monus, PTm.subst_succ, PTm.subst_zero, PTm.subst_pred,
    subst_ap2, subst_pairT, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrMonus (.eqRefl one) (congrAp2 (sumF rowSumBody)
    (congrPred (snd_pair (pairT L_seq p) H)) (congrPairT (fst_pair (pairT L_seq p) H) (.eqRefl i)))

omit [Coefficients] in
private theorem sum_term_zero_of_sum_zero (g : PTm 2) (M x i : PTm n)
    (hsum : Γ ⊢[PRAAx] ap2 (sumF g) M x ≐ zero) (hi : Γ ⊢[PRAAx] lt i M) :
    Γ ⊢[PRAAx] inst2 g i x ≐ zero := by
  let K := monus M (succ i)
  have hM : Γ ⊢[PRAAx] M ≐ i + (one + K) := (eq_add_of_le hi).eqTrans (by ipra_ring)
  have hs1 := (congrAp2 (sumF g) hM (.eqRefl x)).eqTrans (sum_split g i (one + K) x)
  have hs2 := sum_split (Γ := Γ) (offB g) one K (pairT i x)
  have hmid : Γ ⊢[PRAAx] ap2 (sumF (offB g)) one (pairT i x) ≐ inst2 g i x := by
    refine (sum_succ (offB g) zero (pairT i x)).eqTrans ?_
    refine (congrAdd (sum_zero (offB g) (pairT i x)) (.eqRefl _)).eqTrans ((zero_add _).eqTrans ?_)
    change Γ ⊢[PRAAx] inst2 (offB g) zero (pairT i x) ≐ inst2 g i x
    rw [inst2_offB g zero (pairT i x)]
    exact congrInst2 g ((congrAdd (fst_pair i x) (.eqRefl zero)).eqTrans (add_zero i)) (snd_pair i x)
  have htot : Γ ⊢[PRAAx] ap2 (sumF g) i x + (inst2 g i x + ap2 (sumF (offB (offB g))) K (pairT one (pairT i x))) ≐ zero :=
    (congrAdd (.eqRefl _) ((congrAdd hmid (.eqRefl _)).eqSymm.eqTrans hs2.eqSymm)).eqTrans
      (hs1.eqSymm.eqTrans hsum)
  have hright : Γ ⊢[PRAAx] inst2 g i x + ap2 (sumF (offB (offB g))) K (pairT one (pairT i x)) ≐ zero :=
    add_eq_zero_left ((add_comm _ _).eqTrans htot)
  exact add_eq_zero_left hright

omit [Coefficients] in
private theorem dvd_row_of_nzRowBody_ne (L_seq p H i u : PTm n)
    (hne : Γ ⊢[PRAAx] neg (inst2 nzRowBody i (pairT (pairT L_seq p) H) ≐ zero))
    (h1u : Γ ⊢[PRAAx] le one u) (huH : Γ ⊢[PRAAx] lt u H) :
    Γ ⊢[PRAAx] dvd p (entry (entry L_seq u) i) := by
  let S := ap2 (sumF rowSumBody) (pred H) (pairT (pairT L_seq p) i)
  have heq : Γ ⊢[PRAAx] _ := nzRowBody_eq L_seq p H i
  have hS0 : Γ ⊢[PRAAx] S ≐ zero := by
    refine .orE (zero_or_succ S) Prf.hyp0 ?_
    have hz : ((S ≐ succ (pred S)) :: Γ) ⊢[PRAAx] monus one S ≐ zero :=
      (congrMonus (.eqRefl one) Prf.hyp0).eqTrans ((succ_monus_succ zero _).eqTrans (zero_monus _))
    exact .botE _ (hne.wk.impE (heq.wk.eqTrans hz))
  have hu_eq : Γ ⊢[PRAAx] u ≐ succ (pred u) := Common.pos_of_one_le h1u
  have hH_pos : Γ ⊢[PRAAx] H ≐ succ (pred H) := Common.pos_of_one_le (le_trans h1u (le_of_lt huH))
  have hpu : Γ ⊢[PRAAx] lt (pred u) (pred H) :=
    le_congr hu_eq (.eqRefl (pred H)) (Order.le_of_lt_succ (lt_congr (.eqRefl u) hH_pos huH))
  have hterm := sum_term_zero_of_sum_zero rowSumBody (pred H) (pairT (pairT L_seq p) i) (pred u) hS0 hpu
  exact (congrAp2 remF (entry_congr (entry_congr (.eqRefl L_seq) hu_eq) (.eqRefl i)) (.eqRefl p)).eqTrans
    ((inst2_rowSumBody L_seq p i (pred u)).eqSymm.eqTrans hterm)

private def nzRowTermBody : PTm 2 :=
  monus one rowSumBody

omit [Coefficients] in
private theorem exists_nz_row_of_nzRowBody_zero (L_seq p H t : PTm n)
    (hH : Γ ⊢[PRAAx] le two H)
    (hz : Γ ⊢[PRAAx] inst2 nzRowBody t (pairT (pairT L_seq p) H) ≐ zero) :
    Γ ⊢[PRAAx] Fm.ex (le one (var 0) ⋏ lt (var 0) (Syn.shift H) ⋏
      neg (dvd (Syn.shift p) (entry (entry (Syn.shift L_seq) (var 0)) (Syn.shift t)))) := by
  let x := pairT (pairT L_seq p) t
  let u₀ := Search.mu nzRowTermBody (pred H) x
  have hspec : Γ ⊢[PRAAx] _ := Search.search_spec (f := nzRowTermBody) (pred H) u₀ x
  have hu₀_lt : Γ ⊢[PRAAx] lt u₀ (pred H) := by
    refine .orE (lt_or_eq_of_le hspec.andE₁) Prf.hyp0 ?_
    have hall0 : ((u₀ ≐ pred H) :: Γ) ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (pred H)) ⟶
        inst2 rowSumBody (var 0) (Syn.shift x) ≐ zero) := by
      refine .allI (.impI ?_)
      ipra_scope i sh Δ1 shifting [L_seq, p, H, t, u₀, x]
      have hu0_eq : Δ1 ⊢[PRAAx] Syn.shift (pred H) ≐ Search.mu nzRowTermBody (Syn.shift (pred H)) x' := by
        have hs : Δ1 ⊢[PRAAx] Syn.shift (pred H) ≐ u₀' :=
          (shift_eq_fm u₀ (pred H) ▸ (Prf.hyp0 : ((u₀ ≐ pred H) :: Γ) ⊢[PRAAx] u₀ ≐ pred H).shift).wk
            (ψ := lt i (Syn.shift (pred H))).eqSymm
        have heq : u₀' = Search.mu nzRowTermBody (Syn.shift (pred H)) x' := by
          dsimp only [u₀', u₀, sh, x']; unfold Search.mu; simp only [Syn.shift, subst_ap2]
        exact heq ▸ hs
      have hmin := Search.search_minimal (Γ := Δ1) (f := nzRowTermBody) (N := Syn.shift (pred H))
        (i := i) (x := x') (lt_congr (.eqRefl i) hu0_eq Prf.hyp0)
      have hev : Δ1 ⊢[PRAAx] inst2 nzRowTermBody i x' ≐ monus one (inst2 rowSumBody i x') := by
        unfold nzRowTermBody
        rw [inst2]
        simp only [PTm.subst_monus, PTm.subst_succ, PTm.subst_zero]
        exact .eqRefl _
      refine .orE (zero_or_succ (inst2 rowSumBody i x')) Prf.hyp0 ?_
      have hz1 : ((inst2 rowSumBody i x' ≐ succ (pred (inst2 rowSumBody i x'))) :: Δ1) ⊢[PRAAx]
          monus one (inst2 rowSumBody i x') ≐ zero :=
        (congrMonus (.eqRefl one) Prf.hyp0).eqTrans ((succ_monus_succ zero _).eqTrans (zero_monus _))
      exact .botE _ (hmin.wk.impE (hev.wk.eqTrans hz1))
    -- By induction on `M ≤ pred H`, `ap2 (sumF rowSumBody) M x = 0`, contradicting `nzRowBody = 0`.
    have h_sum_le : ∀ (M : PTm n), ((u₀ ≐ pred H) :: Γ) ⊢[PRAAx]
        le M (pred H) ⟶ ap2 (sumF rowSumBody) M x ≐ zero := by
      intro M
      ipra_induct M using [Fm.subst_imp, Fm.subst_eq, subst_le, subst_ap2, PTm.subst_zero, PTm.subst_succ]
      · exact .impI (sum_zero rowSumBody _)
      · refine .impI ?_
        let Δstep : List (Fm PTm (n + 1)) :=
          le (succ (var 0)) (Syn.shift (pred H)) ::
            (le (var 0) (Syn.shift (pred H)) ⟶ ap2 (sumF rowSumBody) (var 0) (Syn.shift x) ≐ zero) ::
            (u₀ ≐ pred H).shift :: Γ.map Fm.shift
        have hle_s : Δstep ⊢[PRAAx] le (succ (var 0)) (Syn.shift (pred H)) := Prf.hyp0
        have ih : Δstep ⊢[PRAAx] le (var 0) (Syn.shift (pred H)) ⟶ ap2 (sumF rowSumBody) (var 0) (Syn.shift x) ≐ zero := Prf.hyp1
        have hall0' : Δstep ⊢[PRAAx] (Fm.all (lt (var 0) (Syn.shift (pred H)) ⟶
            inst2 rowSumBody (var 0) (Syn.shift x) ≐ zero)).shift := hall0.shift.wk.wk
        simp only [Fm.shift, Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_inst2,
          Syn.subst_var, up_zero, Syn.subst_up_shift, PTm.subst_zero] at hall0'
        have hinst := hall0'.allE (var 0)
        simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_inst2, Syn.subst_var, Syn.inst_zero,
          Syn.subst_inst_shift, PTm.subst_zero] at hinst
        exact (sum_succ rowSumBody (var 0) (Syn.shift x)).eqTrans
          ((congrAdd (ih.impE (le_trans (le_succ_self (var 0)) hle_s)) (hinst.impE hle_s)).eqTrans (add_zero zero))
    have hs_zero := (h_sum_le (pred H)).impE (le_refl (pred H))
    have hmon : ((u₀ ≐ pred H) :: Γ) ⊢[PRAAx] monus one (ap2 (sumF rowSumBody) (pred H) x) ≐ zero :=
      ((nzRowBody_eq L_seq p H t).eqSymm.eqTrans hz).wk
    have hm1 : ((u₀ ≐ pred H) :: Γ) ⊢[PRAAx] monus one zero ≐ zero :=
      (congrMonus (.eqRefl one) hs_zero.eqSymm).eqTrans hmon
    exact .botE _ (succ_ne_zero (a := zero) ((monus_zero one).eqSymm.eqTrans hm1))
  have hfound := hspec.andE₂.andE₁.impE hu₀_lt
  have hndvd : Γ ⊢[PRAAx] neg (dvd p (entry (entry L_seq (succ u₀)) t)) := by
    refine .impI ?_
    let Γd : List (Fm PTm n) := dvd p (entry (entry L_seq (succ u₀)) t) :: Γ
    have hterm : Γd ⊢[PRAAx] inst2 rowSumBody u₀ (pairT (pairT L_seq p) t) ≐ zero :=
      (inst2_rowSumBody L_seq p t u₀).wk.eqTrans Prf.hyp0
    have hev : Γd ⊢[PRAAx] inst2 nzRowTermBody u₀ x ≐ monus one zero := by
      unfold nzRowTermBody
      rw [inst2]
      simp only [PTm.subst_monus, PTm.subst_succ, PTm.subst_zero]
      exact congrMonus (.eqRefl one) hterm
    exact succ_ne_zero (a := zero) ((monus_zero one).eqSymm.eqTrans (hev.eqSymm.eqTrans hfound.wk))
  have hH1 := le_trans Common.one_le_two hH
  have hlt_succ : Γ ⊢[PRAAx] lt (succ u₀) H :=
    lt_congr (.eqRefl (succ u₀)) (Common.pos_of_one_le hH1).eqSymm
      (Common.succ_le_succ hu₀_lt)
  have h1_succ : Γ ⊢[PRAAx] le one (succ u₀) := Order.lt_succ_of_le (zero_le u₀)
  refine Prf.exI (succ u₀) ?_
  simp only [neg, dvd, one, Fm.subst_and, Fm.subst_imp, Fm.subst_bot, Fm.subst_eq, subst_le, subst_lt,
    subst_ap2, subst_entry, PTm.subst_succ, PTm.subst_zero, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift]
  exact .andI h1_succ (.andI hlt_succ hndvd)

/-- Coordinate extraction functional `coordAfter φ B (pairT y k) := entry (inst2 φ B y) k`. -/
def coordAfter (φ : PTm 2) : PTm 2 :=
  entry (inst2 φ (var 0) (fstT (var 1))) (sndT (var 1))

omit [Coefficients] in
private theorem inst2_coordAfter (φ : PTm 2) (B y k : PTm n) :
    Γ ⊢[PRAAx] inst2 (coordAfter φ) B (pairT y k) ≐ entry (inst2 φ B y) k := by
  unfold coordAfter
  rw [show inst2 (entry (inst2 φ (var 0) (fstT (var 1))) (sndT (var 1))) B (pairT y k) =
    Syn.subst ![B, pairT y k] (entry (inst2 φ (var 0) (fstT (var 1))) (sndT (var 1))) from rfl]
  simp only [subst_entry, subst_inst2, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact entry_congr (congrInst2 φ (.eqRefl B) (fst_pair y k)) (snd_pair y k)

/-- A vector-valued map `φ(·, y)` of width `I` whose every coordinate `k < I` is a `ℤ/p`-linear
functional on `(p, G)`. -/
def linearVecMapModP (φ : PTm 2) (p G I y : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift I) ⟶
    linearFunctionalModP (coordAfter φ) (Syn.shift p) (Syn.shift G) (pairT (Syn.shift y) (var 0)))
omit [Coefficients] in
ipra_subst linearVecMapModP [subst_lt, subst_linearFunctionalModP, subst_pairT, Syn.subst_shift, Syn.shift_subst]

private theorem linearVecMapModP_at (φ : PTm 2) (p G I y k : PTm n)
    (hlin : Γ ⊢[PRAAx] linearVecMapModP φ p G I y) (hk : Γ ⊢[PRAAx] lt k I) :
    Γ ⊢[PRAAx] linearFunctionalModP (coordAfter φ) p G (pairT y k) := by
  have h1 := hlin.allE k
  simp only [Fm.subst_imp, subst_lt, subst_linearFunctionalModP, subst_pairT, Syn.subst_var,
    Syn.inst_zero, Syn.subst_inst_shift] at h1
  exact h1.impE hk

/-- Equality in `R₀ = 𝔽_p[X]/(X^I)` between a rank-1 single form `a · L_u^p · L_v` and the mapped
cyclotomic row `φ(A₀ · Z^(p u + v), y)` on `1 ≤ u, v < H`. -/
def r0SingleFormEq (φ : PTm 2) (p G R S Z H A₀ I S₁ y a L_seq : PTm n) : Fm PTm n :=
  Fm.all (le one (var 0) ⟶ lt (var 0) (Syn.shift H) ⟶
    Fm.all (le one (var 0) ⟶ lt (var 0) (Syn.shift (Syn.shift H)) ⟶
      coeffScale (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift I)) one
        (coeffMul (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift I)) zero (Syn.shift (Syn.shift S₁))
          (Syn.shift (Syn.shift a))
          (coeffMul (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift I)) zero (Syn.shift (Syn.shift S₁))
            (coeffPower (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift I)) zero (Syn.shift (Syn.shift S₁))
              (entry (Syn.shift (Syn.shift L_seq)) (var 1)) (Syn.shift (Syn.shift p)))
            (entry (Syn.shift (Syn.shift L_seq)) (var 0)))) ≐
      coeffScale (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift I)) one
        (inst2 φ (coeffMul (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift G))
            (Syn.shift (Syn.shift R)) (Syn.shift (Syn.shift S)) (Syn.shift (Syn.shift A₀))
            (coeffPower (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift G))
              (Syn.shift (Syn.shift R)) (Syn.shift (Syn.shift S)) (Syn.shift (Syn.shift Z))
              (rem (Syn.shift (Syn.shift p) * var 1 + var 0) (Syn.shift (Syn.shift H)))))
          (Syn.shift (Syn.shift y)))))
omit [Coefficients] in
ipra_subst r0SingleFormEq [subst_le, subst_lt, subst_coeffScale, subst_coeffMul, subst_coeffPower,
  subst_entry, subst_inst2, subst_ap2, PTm.subst_add, PTm.subst_mul, PTm.subst_succ, PTm.subst_zero,
  Syn.subst_shift, Syn.shift_subst]

private theorem r0_single_form_at (φ : PTm 2) (p G R S Z H A₀ I S₁ y a L_seq u v : PTm n)
    (heq : Γ ⊢[PRAAx] r0SingleFormEq φ p G R S Z H A₀ I S₁ y a L_seq)
    (hu1 : Γ ⊢[PRAAx] le one u) (huH : Γ ⊢[PRAAx] lt u H)
    (hv1 : Γ ⊢[PRAAx] le one v) (hvH : Γ ⊢[PRAAx] lt v H) :
    Γ ⊢[PRAAx] coeffScale p I one (coeffMul p I zero S₁ a
        (coeffMul p I zero S₁ (coeffPower p I zero S₁ (entry L_seq u) p) (entry L_seq v))) ≐
      coeffScale p I one (inst2 φ (coeffMul p G R S A₀
        (coeffPower p G R S Z (rem (p * u + v) H))) y) := by
  unfold r0SingleFormEq at heq
  have h1 := heq.allE u
  simp only [Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_le, subst_lt, subst_coeffScale,
    subst_coeffMul, subst_coeffPower, subst_entry, subst_inst2, subst_ap2, PTm.subst_add,
    PTm.subst_mul, PTm.subst_succ, PTm.subst_zero, Syn.subst_var, fin1_eq, up_zero, up_succ,
    Syn.inst_zero, Syn.subst_inst_shift, Syn.subst_up_shift] at h1
  have h2 := ((h1.impE hu1).impE huH).allE v
  simp only [Fm.subst_imp, Fm.subst_eq, subst_le, subst_lt, subst_coeffScale, subst_coeffMul,
    subst_coeffPower, subst_entry, subst_inst2, subst_ap2, PTm.subst_add, PTm.subst_mul,
    PTm.subst_succ, PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at h2
  exact (h2.impE hv1).impE hvH

private def aRowSeq (L_seq t H pInv : PTm n) : PTm n :=
  sequence (entry (entry (fstT (fstT (var 1))) (rem (sndT (sndT (var 1)) * var 0) (fstT (sndT (var 1)))))
    (sndT (fstT (var 1)))) H (pairT (pairT L_seq t) (pairT H pInv))
omit [Coefficients] in
ipra_subst aRowSeq [subst_sequence, subst_pairT]

omit [Coefficients] in
private theorem a_row_seq_at (L_seq t H pInv x : PTm n) (hx : Γ ⊢[PRAAx] lt x H) :
    Γ ⊢[PRAAx] entry (aRowSeq L_seq t H pInv) x ≐ entry (entry L_seq (rem (pInv * x) H)) t := by
  refine (sequence_decode _ hx).eqTrans ?_
  simp only [inst2, subst_entry, subst_ap2, PTm.subst_mul, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact entry_congr (entry_congr ((congrFst (fst_pair _ _)).eqTrans (fst_pair L_seq t))
    (congrAp2 remF (congrMul ((congrSnd (snd_pair _ _)).eqTrans (snd_pair H pInv)) (.eqRefl x))
      ((congrFst (snd_pair _ _)).eqTrans (fst_pair H pInv))))
    ((congrSnd (fst_pair _ _)).eqTrans (snd_pair L_seq t))

private def bRowSeq (L_seq t H : PTm n) : PTm n :=
  sequence (entry (entry (fstT (var 1)) (var 0)) (sndT (var 1))) H (pairT L_seq t)
omit [Coefficients] in
ipra_subst bRowSeq [subst_sequence, subst_pairT]

omit [Coefficients] in
private theorem b_row_seq_at (L_seq t H y : PTm n) (hy : Γ ⊢[PRAAx] lt y H) :
    Γ ⊢[PRAAx] entry (bRowSeq L_seq t H) y ≐ entry (entry L_seq y) t := by
  refine (sequence_decode _ hy).eqTrans ?_
  simp only [inst2, subst_entry, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact entry_congr (entry_congr (fst_pair L_seq t) (.eqRefl y)) (snd_pair L_seq t)

omit [Coefficients] in
private theorem inv_unit_lt (H pInv x : PTm n) (hH1 : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] lt (rem (pInv * x) H) H :=
  (div_mod_at (x := pInv * x) (Common.pos_of_one_le hH1)).andE₂

omit [Coefficients] in
private theorem inv_unit_ge_one (p H pInv x : PTm n)
    (hH2 : Γ ⊢[PRAAx] le two H) (hferm : Γ ⊢[PRAAx] rem (p * pInv) H ≐ one)
    (hx1 : Γ ⊢[PRAAx] le one x) (hxH : Γ ⊢[PRAAx] lt x H) :
    Γ ⊢[PRAAx] le one (rem (pInv * x) H) := by
  have hH1 : Γ ⊢[PRAAx] le one H := le_trans Common.one_le_two hH2
  have hH_pos := Common.pos_of_one_le hH1
  let u := rem (pInv * x) H
  refine .orE (zero_or_succ u) ?_ ?_
  · have hd1 : ((u ≐ zero) :: Γ) ⊢[PRAAx] rem (p * u) H ≐ zero :=
      (congrAp2 remF (congrMul (.eqRefl p) (Prf.hyp0 : ((u ≐ zero) :: Γ) ⊢[PRAAx] u ≐ zero)) (.eqRefl H)).eqTrans
        ((congrAp2 remF (mul_zero p) (.eqRefl H)).eqTrans (rem_zero H))
    have hd2 : ((u ≐ zero) :: Γ) ⊢[PRAAx] rem (p * u) H ≐ rem x H :=
      (rem_mul_congr_both hH_pos.wk (.eqRefl (rem p H)) (rem_idem hH1.wk)).eqTrans
        ((congrAp2 remF (mul_assoc p pInv x).eqSymm (.eqRefl H)).eqTrans
          ((rem_mul_congr_both hH_pos.wk (hferm.wk.eqTrans
            (Division.div_mod_of_lt hH_pos.wk hH2.wk).andE₂.eqSymm)
            (.eqRefl (rem x H))).eqTrans (congrAp2 remF (one_mul x) (.eqRefl H))))
    have hx0 : ((u ≐ zero) :: Γ) ⊢[PRAAx] x ≐ zero :=
      (Division.div_mod_of_lt hH_pos.wk hxH.wk).andE₂.eqSymm.eqTrans (hd2.eqSymm.eqTrans hd1)
    exact .botE _ (succ_ne_zero ((Common.pos_of_one_le hx1.wk).eqSymm.eqTrans hx0))
  · exact le_congr (.eqRefl one) Prf.hyp0.eqSymm (Order.lt_succ_of_le (zero_le _))

omit [Coefficients] in
private theorem inv_unit_shift_rem (p H pInv x v : PTm n)
    (hH2 : Γ ⊢[PRAAx] le two H) (hferm : Γ ⊢[PRAAx] rem (p * pInv) H ≐ one) :
    Γ ⊢[PRAAx] rem (p * rem (pInv * x) H + v) H ≐ rem (x + v) H := by
  have hH1 : Γ ⊢[PRAAx] le one H := le_trans Common.one_le_two hH2
  have hH_pos := Common.pos_of_one_le hH1
  have hm : Γ ⊢[PRAAx] rem (p * rem (pInv * x) H) H ≐ rem x H :=
    (rem_mul_congr_both hH_pos (.eqRefl (rem p H)) (rem_idem hH1)).eqTrans
      ((congrAp2 remF (mul_assoc p pInv x).eqSymm (.eqRefl H)).eqTrans
        ((rem_mul_congr_both hH_pos (hferm.eqTrans
          (Division.div_mod_of_lt hH_pos hH2).andE₂.eqSymm)
          (.eqRefl (rem x H))).eqTrans (congrAp2 remF (one_mul x) (.eqRefl H))))
  exact rem_add_congr hH_pos hm (.eqRefl (rem v H))

omit [Coefficients] in
private theorem hord_a_aux (p I a : PTm n) :
    let s := Search.mu nzCoordBody I (pairT a p)
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift s) ⟶ lt (var 0) (Syn.shift I) ⟶
      dvd (Syn.shift p) (entry (Syn.shift a) (var 0))) := by
  intro s
  refine .allI (.impI (.impI ?_))
  ipra_scope i sh Δ1 shifting [p, I, a, s]
  have his : Δ1 ⊢[PRAAx] lt i s' := Prf.hyp1
  have hs_le' : Δ1 ⊢[PRAAx] le s' (Search.mu nzCoordBody I' (pairT a' p')) := by
    dsimp only [s', s, sh]
    unfold Search.mu; simp only [Syn.shift, subst_ap2, subst_pairT]; exact le_refl _
  have hmin := Search.search_minimal (Γ := Δ1) (f := nzCoordBody) (N := I') (i := i)
    (x := pairT a' p') (lt_of_lt_of_le his hs_le')
  exact (nzCoordBody_zero_iff a' p' i).2 hmin

omit [Coefficients] in
private theorem hord_L_aux (L_seq p H I u : PTm n)
    (hu1 : Γ ⊢[PRAAx] le one u) (huH : Γ ⊢[PRAAx] lt u H) :
    let t := Search.mu nzRowBody I (pairT (pairT L_seq p) H)
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶ lt (var 0) (Syn.shift I) ⟶
      dvd (Syn.shift p) (entry (Syn.shift (entry L_seq u)) (var 0))) := by
  intro t
  refine .allI (.impI (.impI ?_))
  ipra_scope i sh Δ1 shifting [L_seq, p, H, I, t, u]
  have hit : Δ1 ⊢[PRAAx] lt i t' := Prf.hyp1
  have ht_le' : Δ1 ⊢[PRAAx] le t' (Search.mu nzRowBody I' (pairT (pairT L_seq' p') H')) := by
    dsimp only [t', t, sh]
    unfold Search.mu; simp only [Syn.shift, subst_ap2, subst_pairT]; exact le_refl _
  have hmin := Search.search_minimal (Γ := Δ1) (f := nzRowBody) (N := I') (i := i)
    (x := pairT (pairT L_seq' p') H') (lt_of_lt_of_le hit ht_le')
  have hd := dvd_row_of_nzRowBody_ne L_seq' p' H' i u' hmin (shift_le_one hu1).wk.wk
    (shift_lt_fm u H ▸ huH.shift).wk.wk
  rw [show Syn.shift (entry L_seq u) = entry L_seq' u' by
    dsimp only [L_seq', u', sh]; exact shift_entry_tm L_seq u]
  exact hd

private theorem r0_single_form_zero_contra [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
    (φ : PTm 2) (p G R S Z H A₀ I S₁ y a L_seq r₀ k₀ u v : PTm n)
    (heq : Γ ⊢[PRAAx] r0SingleFormEq φ p G R S Z H A₀ I S₁ y a L_seq)
    (hk₀ : Γ ⊢[PRAAx] lt k₀ I)
    (hnz : Γ ⊢[PRAAx] neg (dvd p (entry (inst2 φ (coeffMul p G R S A₀ (coeffPower p G R S Z r₀)) y) k₀)))
    (hu1 : Γ ⊢[PRAAx] le one u) (huH : Γ ⊢[PRAAx] lt u H)
    (hv1 : Γ ⊢[PRAAx] le one v) (hvH : Γ ⊢[PRAAx] lt v H)
    (hrem_r₀ : Γ ⊢[PRAAx] rem (p * u + v) H ≐ r₀)
    (hM0 : Γ ⊢[PRAAx] dvd p (entry (coeffMul p I zero S₁ a
      (coeffMul p I zero S₁ (coeffPower p I zero S₁ (entry L_seq u) p) (entry L_seq v))) k₀)) :
    Γ ⊢[PRAAx] Fm.bot := by
  have heq_uv := r0_single_form_at φ p G R S Z H A₀ I S₁ y a L_seq u v heq hu1 huH hv1 hvH
  have heq_rem := rem_eq_of_scale_one_eq p I _ _ k₀ heq_uv hk₀
  have hpow_r : Γ ⊢[PRAAx] coeffPower p G R S Z (rem (p * u + v) H) ≐ coeffPower p G R S Z r₀ :=
    coeff_power_congr p G R S (.eqRefl Z) hrem_r₀
  have hN_eq : Γ ⊢[PRAAx] entry (inst2 φ (coeffMul p G R S A₀ (coeffPower p G R S Z r₀)) y) k₀ ≐
      entry (inst2 φ (coeffMul p G R S A₀ (coeffPower p G R S Z (rem (p * u + v) H))) y) k₀ :=
    entry_congr (congrInst2 φ (mul_pair_congr p G R S (.eqRefl A₀) hpow_r.eqSymm) (.eqRefl y)) (.eqRefl k₀)
  exact hnz.impE (((congrAp2 remF hN_eq (.eqRefl p)).eqTrans heq_rem.eqSymm).eqTrans hM0)

/-- General first-visible-coefficient rank obstruction (`fr:thm:obstruct`): over primes `p, H` with
`p ∤ H` and `H ∤ (p - 1)`, no rank-1 single form `a · L_u^p · L_v` in `R₀ = 𝔽_p[X]/(X^I)` can match a
linearly mapped cyclotomic row `φ(A₀ · Z^(p u + v), y)` as soon as at least one entry survives modulo `p`. -/
theorem first_visible_coefficient_obstruction [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
    (φ : PTm 2) (p G R S Z H A₀ I S₁ y a L_seq r₀ k₀ : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hH : Γ ⊢[PRAAx] prime H)
    (ndpH : Γ ⊢[PRAAx] neg (dvd p H)) (ndHp : Γ ⊢[PRAAx] neg (dvd H (pred p)))
    (hG : Γ ⊢[PRAAx] le one G) (hR : Γ ⊢[PRAAx] lt R (pw p G)) (hI : Γ ⊢[PRAAx] le two I)
    (hsep : Γ ⊢[PRAAx] separatedPowers p G R S Z H)
    (hlin : Γ ⊢[PRAAx] linearVecMapModP φ p G I y)
    (hr₀ : Γ ⊢[PRAAx] lt r₀ H) (hk₀ : Γ ⊢[PRAAx] lt k₀ I)
    (hnz : Γ ⊢[PRAAx] neg (dvd p (entry (inst2 φ (coeffMul p G R S A₀ (coeffPower p G R S Z r₀)) y) k₀))) :
    Γ ⊢[PRAAx] neg (r0SingleFormEq φ p G R S Z H A₀ I S₁ y a L_seq) := by
  refine .impI ?_
  let Γ0 := r0SingleFormEq φ p G R S Z H A₀ I S₁ y a L_seq :: Γ
  have heq : Γ0 ⊢[PRAAx] r0SingleFormEq φ p G R S Z H A₀ I S₁ y a L_seq := Prf.hyp0
  have hp_w : Γ0 ⊢[PRAAx] prime p := hp.wk
  have hH_w : Γ0 ⊢[PRAAx] prime H := hH.wk
  have ndpH_w : Γ0 ⊢[PRAAx] neg (dvd p H) := ndpH.wk
  have ndHp_w : Γ0 ⊢[PRAAx] neg (dvd H (pred p)) := ndHp.wk
  have hG_w : Γ0 ⊢[PRAAx] le one G := hG.wk
  have hR_w : Γ0 ⊢[PRAAx] lt R (pw p G) := hR.wk
  have hI_w : Γ0 ⊢[PRAAx] le two I := hI.wk
  have hsep_w : Γ0 ⊢[PRAAx] separatedPowers p G R S Z H := hsep.wk
  have hlin_w : Γ0 ⊢[PRAAx] linearVecMapModP φ p G I y := hlin.wk
  have hr₀_w : Γ0 ⊢[PRAAx] lt r₀ H := hr₀.wk
  have hk₀_w : Γ0 ⊢[PRAAx] lt k₀ I := hk₀.wk
  have hnz_w : Γ0 ⊢[PRAAx] neg (dvd p (entry (inst2 φ (coeffMul p G R S A₀ (coeffPower p G R S Z r₀)) y) k₀)) := hnz.wk
  have hH3 := prime_ge_three_of_obstruction p H hp_w hH_w ndpH_w ndHp_w
  have hH2 : Γ0 ⊢[PRAAx] le two H := le_trans (le_succ_self two) hH3
  have hH1 : Γ0 ⊢[PRAAx] le one H := le_trans Common.one_le_two hH2
  have hH_pos := Common.pos_of_one_le hH1
  have ndHp' := neg_dvd_symm_of_primes p H hp_w hH_w ndpH_w
  let pInv := pw p (pred (pred H))
  have hferm : Γ0 ⊢[PRAAx] rem (p * pInv) H ≐ one := by
    have hpred2 : Γ0 ⊢[PRAAx] le two (pred H) :=
      Order.le_of_lt_succ (lt_congr (.eqRefl two) hH_pos hH3)
    have hpred1 : Γ0 ⊢[PRAAx] le one (pred H) := le_trans Common.one_le_two hpred2
    have hpows : Γ0 ⊢[PRAAx] pw p (pred H) ≐ p * pInv :=
      (congrPw (.eqRefl p) (Common.pos_of_one_le hpred1)).eqTrans
        ((pw_succ p (pred (pred H))).eqTrans (mul_comm pInv p))
    have h1H : Γ0 ⊢[PRAAx] lt one H := hH2
    exact (congrAp2 remF hpows.eqSymm (.eqRefl H)).eqTrans
      ((fermat_unit_at hH_w ndHp').eqTrans (Division.div_mod_of_lt hH_pos h1H).andE₂)
  let s := Search.mu nzCoordBody I (pairT a p)
  let t := Search.mu nzRowBody I (pairT (pairT L_seq p) H)
  have hs_spec : Γ0 ⊢[PRAAx] _ := Search.search_spec (f := nzCoordBody) I s (pairT a p)
  have ht_spec : Γ0 ⊢[PRAAx] _ := Search.search_spec (f := nzRowBody) I t (pairT (pairT L_seq p) H)
  let k := s + (p + one) * t
  -- Split directly on `k < I` vs `I ≤ k`:
  refine .orE (lt_or_le k I) ?_ ?_
  · have hkI0 : (lt k I :: Γ0) ⊢[PRAAx] lt k I := Prf.hyp0
    have hsI0 : (lt k I :: Γ0) ⊢[PRAAx] lt s I :=
      lt_of_le_of_lt (le_add_right s ((p + one) * t)) hkI0
    have h1p0 : (lt k I :: Γ0) ⊢[PRAAx] le one (p + one) :=
      le_congr (zero_add one) (.eqRefl _) (add_le_add_right one (zero_le p))
    have htI0 : (lt k I :: Γ0) ⊢[PRAAx] lt t I :=
      lt_of_le_of_lt (le_trans (le_congr (one_mul t) (.eqRefl _) (mul_le_mul_right t h1p0))
        (le_add_left ((p + one) * t) s)) hkI0
    have hcase1 : Γ0 ⊢[PRAAx] lt s I ⟶ lt t I ⟶ lt k I ⟶ Fm.bot := by
      refine .impI (.impI (.impI ?_))
      focus
        let Γpos := lt k I :: lt t I :: lt s I :: Γ0
        have hwk_pos : ∀ (ψ : Fm PTm n), (Γ0 ⊢[PRAAx] ψ) → (Γpos ⊢[PRAAx] ψ) := fun _ h => h.wk.wk.wk
        have hkI_pos : Γpos ⊢[PRAAx] lt k I := Prf.hyp0
        have htI_pos : Γpos ⊢[PRAAx] lt t I := Prf.hyp1
        have hsI_pos : Γpos ⊢[PRAAx] lt s I := Prf.hyp2
        have hnz_as : Γpos ⊢[PRAAx] neg (dvd p (entry a s)) :=
          (nzCoordBody_zero_iff a p s).1 (hs_spec.andE₂.andE₁.wk.wk.wk.impE hsI_pos)
        have hord_a_pos : Γpos ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift s) ⟶ lt (var 0) (Syn.shift I) ⟶
            dvd (Syn.shift p) (entry (Syn.shift a) (var 0))) := by
          refine .allI (.impI (.impI ?_))
          ipra_scope i sh Δ1 shifting [p, I, a, s]
          have his : Δ1 ⊢[PRAAx] lt i s' := Prf.hyp1
          have hs_le' : Δ1 ⊢[PRAAx] le s' (Search.mu nzCoordBody I' (pairT a' p')) := by
            dsimp only [s', s, sh]
            unfold Search.mu; simp only [Syn.shift, subst_ap2, subst_pairT]; exact le_refl _
          have hmin := Search.search_minimal (Γ := Δ1) (f := nzCoordBody) (N := I') (i := i)
            (x := pairT a' p') (lt_of_lt_of_le his hs_le')
          exact (nzCoordBody_zero_iff a' p' i).2 hmin
        have hex_u₀ := exists_nz_row_of_nzRowBody_zero L_seq p H t hH2.wk.wk.wk
          (ht_spec.andE₂.andE₁.wk.wk.wk.impE htI_pos)
        refine Prf.exE hex_u₀ ?_
        let Δ := (le one (var 0) ⋏ lt (var 0) (Syn.shift H) ⋏
          neg (dvd (Syn.shift p) (entry (entry (Syn.shift L_seq) (var 0)) (Syn.shift t)))) :: Γpos.map Fm.shift
        let u₀ : PTm (n + 1) := var 0
        have hu₀1 : Δ ⊢[PRAAx] le one u₀ := Prf.hyp0.andE₁
        have hu₀H : Δ ⊢[PRAAx] lt u₀ (Syn.shift H) := Prf.hyp0.andE₂.andE₁
        have hnz_u₀ : Δ ⊢[PRAAx] neg (dvd (Syn.shift p) (entry (entry (Syn.shift L_seq) u₀) (Syn.shift t))) :=
          Prf.hyp0.andE₂.andE₂
        have hp' : Δ ⊢[PRAAx] prime (Syn.shift p) := by
          have hs := (hwk_pos _ hp_w).shift; rw [shift_prime] at hs; exact hs.wk
        have hH' : Δ ⊢[PRAAx] prime (Syn.shift H) := by
          have hs := (hwk_pos _ hH_w).shift; rw [shift_prime] at hs; exact hs.wk
        have ndpH' : Δ ⊢[PRAAx] neg (dvd (Syn.shift p) (Syn.shift H)) := by
          have hs := (hwk_pos _ ndpH_w).shift
          simp only [neg, dvd, Fm.shift, Fm.subst_imp, Fm.subst_bot, Fm.subst_eq, subst_ap2,
            PTm.subst_zero] at hs
          exact hs.wk
        have ndHp' : Δ ⊢[PRAAx] neg (dvd (Syn.shift H) (pred (Syn.shift p))) := by
          have hs := (hwk_pos _ ndHp_w).shift
          simp only [neg, dvd, Fm.shift, Fm.subst_imp, Fm.subst_bot, Fm.subst_eq, subst_ap2,
            PTm.subst_pred, PTm.subst_zero] at hs
          exact hs.wk
        have hG' : Δ ⊢[PRAAx] le one (Syn.shift G) := (shift_le_one (hwk_pos _ hG_w)).wk
        have hR' : Δ ⊢[PRAAx] lt (Syn.shift R) (pw (Syn.shift p) (Syn.shift G)) := by
          have hs := (hwk_pos _ hR_w).shift
          rw [shift_lt_fm, shift_pw_tm] at hs
          exact hs.wk
        have hI2' : Δ ⊢[PRAAx] le two (Syn.shift I) := (shift_le_two (hwk_pos _ hI_w)).wk
        have hH1' : Δ ⊢[PRAAx] le one (Syn.shift H) := (shift_le_one hH1.wk.wk.wk).wk
        have hH2' : Δ ⊢[PRAAx] le two (Syn.shift H) := (shift_le_two hH2.wk.wk.wk).wk
        have hH_pos' := Common.pos_of_one_le hH1'
        have hkI' : Δ ⊢[PRAAx] lt (Syn.shift k) (Syn.shift I) := (shift_lt_fm k I ▸ hkI_pos.shift).wk
        have hs_le_t_ord : Δ ⊢[PRAAx] Syn.shift k ≐ Syn.shift s + (Syn.shift p + one) * Syn.shift t := by
          dsimp only [k]; simp only [Syn.shift, PTm.subst_add, PTm.subst_mul, PTm.subst_succ, PTm.subst_zero]
          exact .eqRefl _
        have hferm' : Δ ⊢[PRAAx] rem (Syn.shift p * Syn.shift pInv) (Syn.shift H) ≐ one := by
          have hs := (hwk_pos _ hferm).shift
          simp only [Fm.shift, Fm.subst_eq, subst_ap2, PTm.subst_mul, PTm.subst_succ, PTm.subst_zero] at hs
          exact hs.wk
        have hsep' : Δ ⊢[PRAAx] separatedPowers (Syn.shift p) (Syn.shift G) (Syn.shift R) (Syn.shift S)
            (Syn.shift Z) (Syn.shift H) := by
          have hs := (hwk_pos _ hsep_w).shift
          simp only [Fm.shift, subst_separatedPowers] at hs
          exact hs.wk
        have hlin' : Δ ⊢[PRAAx] linearFunctionalModP (coordAfter φ) (Syn.shift p) (Syn.shift G)
            (pairT (Syn.shift y) (Syn.shift k)) := by
          have hlat := linearVecMapModP_at φ p G I y k (hwk_pos _ hlin_w) hkI_pos
          have hs := hlat.shift
          simp only [Fm.shift, subst_linearFunctionalModP, subst_pairT] at hs
          exact hs.wk
        have heq' : Δ ⊢[PRAAx] r0SingleFormEq φ (Syn.shift p) (Syn.shift G) (Syn.shift R) (Syn.shift S)
            (Syn.shift Z) (Syn.shift H) (Syn.shift A₀) (Syn.shift I) (Syn.shift S₁) (Syn.shift y)
            (Syn.shift a) (Syn.shift L_seq) := by
          have hs := (hwk_pos _ heq).shift
          simp only [Fm.shift, subst_r0SingleFormEq] at hs
          exact hs.wk
        have hnz_as' : Δ ⊢[PRAAx] neg (dvd (Syn.shift p) (entry (Syn.shift a) (Syn.shift s))) := by
          have hs := hnz_as.shift
          simp only [neg, dvd, Fm.shift, Fm.subst_imp, Fm.subst_bot, Fm.subst_eq, subst_ap2,
            subst_entry, PTm.subst_zero] at hs
          exact hs.wk
        have hord_a' : Δ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (Syn.shift s)) ⟶
            lt (var 0) (Syn.shift (Syn.shift I)) ⟶
            dvd (Syn.shift (Syn.shift p)) (entry (Syn.shift (Syn.shift a)) (var 0))) := by
          have hs := hord_a_pos.shift
          simp only [Fm.shift, Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_ap2, subst_entry,
            PTm.subst_zero, Syn.subst_var, up_zero, Syn.subst_up_shift] at hs
          exact hs.wk
        have hord_row_at : ∀ {Ξ : List (Fm PTm (n + 1))} (u : PTm (n + 1)),
            (Ξ ⊢[PRAAx] le one u) → (Ξ ⊢[PRAAx] lt u (Syn.shift H)) →
            (Ξ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (Syn.shift t)) ⟶
              lt (var 0) (Syn.shift (Syn.shift I)) ⟶
              dvd (Syn.shift (Syn.shift p)) (entry (Syn.shift (entry (Syn.shift L_seq) u)) (var 0)))) := by
          intro Ξ u hu1 huH
          refine .allI (.impI (.impI ?_))
          let Ξ1 := (lt (var 0) (Syn.shift (Syn.shift I)) :: lt (var 0) (Syn.shift (Syn.shift t)) :: Ξ.map Fm.shift)
          let i : PTm (n + 2) := var 0
          have hit : Ξ1 ⊢[PRAAx] lt i (Syn.shift (Syn.shift t)) := Prf.hyp1
          have ht_le_sh : Ξ1 ⊢[PRAAx] le (Syn.shift (Syn.shift t))
              (Search.mu nzRowBody (Syn.shift (Syn.shift I))
                (pairT (pairT (Syn.shift (Syn.shift L_seq)) (Syn.shift (Syn.shift p))) (Syn.shift (Syn.shift H)))) := by
            dsimp only [t]
            unfold Search.mu; simp only [Syn.shift, subst_ap2, subst_pairT]; exact le_refl _
          have hmin := Search.search_minimal (Γ := Ξ1) (f := nzRowBody)
            (N := Syn.shift (Syn.shift I)) (i := i)
            (x := pairT (pairT (Syn.shift (Syn.shift L_seq)) (Syn.shift (Syn.shift p))) (Syn.shift (Syn.shift H)))
            (lt_of_lt_of_le hit ht_le_sh)
          have hu1' : Ξ1 ⊢[PRAAx] le one (Syn.shift u) := (shift_le_one hu1).wk.wk
          have huH' : Ξ1 ⊢[PRAAx] lt (Syn.shift u) (Syn.shift (Syn.shift H)) :=
            (shift_lt_fm u (Syn.shift H) ▸ huH.shift).wk.wk
          have hd := dvd_row_of_nzRowBody_ne (Syn.shift (Syn.shift L_seq)) (Syn.shift (Syn.shift p))
            (Syn.shift (Syn.shift H)) i (Syn.shift u) hmin hu1' huH'
          rwa [shift_entry_tm (Syn.shift L_seq) u]
        have hord_u₀ := hord_row_at u₀ hu₀1 hu₀H
        -- Step 1a: evaluate at `(u₀, u₀)` to get visible index `r₁ = rem (p * u₀ + u₀) H`.
        let r₁ := rem (Syn.shift p * u₀ + u₀) (Syn.shift H)
        have hr₁_lt : Δ ⊢[PRAAx] lt r₁ (Syn.shift H) := (div_mod_at hH_pos').andE₂
        have hnz_r₁ : Δ ⊢[PRAAx] neg (dvd (Syn.shift p) (inst2 (coordAfter φ)
            (coeffMul (Syn.shift p) (Syn.shift G) (Syn.shift R) (Syn.shift S) (Syn.shift A₀)
              (coeffPower (Syn.shift p) (Syn.shift G) (Syn.shift R) (Syn.shift S) (Syn.shift Z) r₁))
            (pairT (Syn.shift y) (Syn.shift k)))) := by
          have hlead := r0_single_form_leading_coord (Syn.shift p) (Syn.shift I) (Syn.shift S₁)
            (Syn.shift a) (entry (Syn.shift L_seq) u₀) (entry (Syn.shift L_seq) u₀)
            (Syn.shift s) (Syn.shift t) hp' hI2' hord_a' hord_u₀ hord_u₀
            (lt_congr hs_le_t_ord (.eqRefl _) hkI')
          have heq_u₀ := r0_single_form_at φ (Syn.shift p) (Syn.shift G) (Syn.shift R) (Syn.shift S)
            (Syn.shift Z) (Syn.shift H) (Syn.shift A₀) (Syn.shift I) (Syn.shift S₁) (Syn.shift y)
            (Syn.shift a) (Syn.shift L_seq) u₀ u₀ heq' hu₀1 hu₀H hu₀1 hu₀H
          have hrem_u₀ := rem_eq_of_scale_one_eq (Syn.shift p) (Syn.shift I) _ _ (Syn.shift k) heq_u₀ hkI'
          have hprod_nz : Δ ⊢[PRAAx] neg (dvd (Syn.shift p)
              (entry (Syn.shift a) (Syn.shift s) * entry (entry (Syn.shift L_seq) u₀) (Syn.shift t) *
                entry (entry (Syn.shift L_seq) u₀) (Syn.shift t))) := by
            refine .impI ?_
            refine .orE (euclid_lemma_at hp'.wk Prf.hyp0) ?_ ?_
            · exact .orE (euclid_lemma_at hp'.wk.wk Prf.hyp0)
                (hnz_as'.wk.wk.wk.impE Prf.hyp0) (hnz_u₀.wk.wk.wk.impE Prf.hyp0)
            · exact hnz_u₀.wk.wk.impE Prf.hyp0
          refine .impI ?_
          refine hprod_nz.wk.impE (hlead.eqSymm.wk.eqTrans
            ((congrAp2 remF (entry_congr (.eqRefl _) hs_le_t_ord.eqSymm.wk) (.eqRefl _)).eqTrans
              (hrem_u₀.wk.eqTrans ?_)))
          exact (congrAp2 remF (inst2_coordAfter φ _ (Syn.shift y) (Syn.shift k)).eqSymm.wk (.eqRefl _)).eqTrans
            Prf.hyp0
        -- Step 1b: build `outerRowModP` for `(aSeq, bSeq)` and invoke `single_row_functional_not_rank_one`.
        let aSeq := aRowSeq (Syn.shift L_seq) (Syn.shift t) (Syn.shift H) (Syn.shift pInv)
        let bSeq := bRowSeq (Syn.shift L_seq) (Syn.shift t) (Syn.shift H)
        have hnot := single_row_functional_not_rank_one (coordAfter φ)
          (Syn.shift p) (Syn.shift G) (Syn.shift R) (Syn.shift S) (Syn.shift Z) (Syn.shift H)
          (Syn.shift A₀) (pairT (Syn.shift y) (Syn.shift k)) r₁ (entry (Syn.shift a) (Syn.shift s))
          aSeq bSeq hp' hH' ndpH' ndHp' hG' hR' hsep' hlin' hr₁_lt hnz_r₁
        refine hnot.impE (.allI (.impI (.impI ?_)))
        let x : PTm (n + 2) := var 0
        let sh1 : PTm (n + 1) → PTm (n + 2) := Syn.shift
        let Δ1 : List (Fm PTm (n + 2)) :=
          lt x (Syn.shift (Syn.shift H)) :: le one x :: Δ.map Fm.shift
        let wk1 : ∀ {ψ : Fm PTm (n + 1)}, (Δ ⊢[PRAAx] ψ) → (Δ1 ⊢[PRAAx] ψ.shift) := fun h => h.shift.wk.wk
        -- Shift Δ objects cleanly along `sh1` into `Δ1`:
        have hp_1 : Δ1 ⊢[PRAAx] prime (Syn.shift (Syn.shift p)) := by
          have hs := hp'.shift; rw [shift_prime] at hs; exact hs.wk.wk
        have hH1_1 : Δ1 ⊢[PRAAx] le one (Syn.shift (Syn.shift H)) := (shift_le_one hH1').wk.wk
        have hH2_1 : Δ1 ⊢[PRAAx] le two (Syn.shift (Syn.shift H)) := (shift_le_two hH2').wk.wk
        have hI2_1 : Δ1 ⊢[PRAAx] le two (Syn.shift (Syn.shift I)) := (shift_le_two hI2').wk.wk
        have hx1 : Δ1 ⊢[PRAAx] le one x := Prf.hyp1
        have hxH : Δ1 ⊢[PRAAx] lt x (Syn.shift (Syn.shift H)) := Prf.hyp0
        refine .allI (.impI (.impI ?_))
        let y' : PTm (n + 3) := var 0
        let sh2 : PTm (n + 2) → PTm (n + 3) := Syn.shift
        let Δ2 : List (Fm PTm (n + 3)) :=
          lt y' (sh2 (Syn.shift (Syn.shift H))) :: le one y' :: Δ1.map Fm.shift
        let wk2 : ∀ {ψ : Fm PTm (n + 1)}, (Δ ⊢[PRAAx] ψ) → (Δ2 ⊢[PRAAx] ψ.shift.shift) :=
          fun h => (wk1 h).shift.wk.wk
        let p2 := sh2 (Syn.shift (Syn.shift p))
        let G2 := sh2 (Syn.shift (Syn.shift G))
        let R2 := sh2 (Syn.shift (Syn.shift R))
        let S2 := sh2 (Syn.shift (Syn.shift S))
        let Z2 := sh2 (Syn.shift (Syn.shift Z))
        let H2 := sh2 (Syn.shift (Syn.shift H))
        let A₀2 := sh2 (Syn.shift (Syn.shift A₀))
        let y2 := sh2 (Syn.shift (Syn.shift y))
        let k2 := sh2 (Syn.shift (Syn.shift k))
        let a2 := sh2 (Syn.shift (Syn.shift a))
        let L2 := sh2 (Syn.shift (Syn.shift L_seq))
        let s2 := sh2 (Syn.shift (Syn.shift s))
        let t2 := sh2 (Syn.shift (Syn.shift t))
        let I2 := sh2 (Syn.shift (Syn.shift I))
        let S₁2 := sh2 (Syn.shift (Syn.shift S₁))
        let pInv2 := sh2 (Syn.shift (Syn.shift pInv))
        let x2 := sh2 x
        have hy1 : Δ2 ⊢[PRAAx] le one y' := Prf.hyp1
        have hyH : Δ2 ⊢[PRAAx] lt y' H2 := Prf.hyp0
        have hx1_2 : Δ2 ⊢[PRAAx] le one x2 := (shift_le_one hx1).wk.wk
        have hxH_2 : Δ2 ⊢[PRAAx] lt x2 H2 := (shift_lt_fm x (Syn.shift (Syn.shift H)) ▸ hxH.shift).wk.wk
        have hp_2 : Δ2 ⊢[PRAAx] prime p2 := by
          have hs := hp_1.shift; rw [shift_prime] at hs; exact hs.wk.wk
        have hH1_2 : Δ2 ⊢[PRAAx] le one H2 := (shift_le_one hH1_1).wk.wk
        have hH2_2 : Δ2 ⊢[PRAAx] le two H2 := (shift_le_two hH2_1).wk.wk
        have hI2_2 : Δ2 ⊢[PRAAx] le two I2 := (shift_le_two hI2_1).wk.wk
        have hferm2 : Δ2 ⊢[PRAAx] rem (p2 * pInv2) H2 ≐ one := by
          have hs := wk2 hferm'
          simpa only [p2, pInv2, H2, sh2, Syn.shift, Fm.shift, Fm.subst_eq, subst_ap2, PTm.subst_mul,
            PTm.subst_succ, PTm.subst_zero] using hs
        let u := rem (pInv2 * x2) H2
        have hu1 : Δ2 ⊢[PRAAx] le one u := inv_unit_ge_one p2 H2 pInv2 x2 hH2_2 hferm2 hx1_2 hxH_2
        have huH : Δ2 ⊢[PRAAx] lt u H2 := inv_unit_lt H2 pInv2 x2 hH1_2
        have hrem_uv : Δ2 ⊢[PRAAx] rem (p2 * u + y') H2 ≐ rem (x2 + y') H2 :=
          inv_unit_shift_rem p2 H2 pInv2 x2 y' hH2_2 hferm2
        have hkI2 : Δ2 ⊢[PRAAx] lt k2 I2 := by
          have hs := wk2 hkI'
          rwa [shift_lt_fm, shift_lt_fm] at hs
        have hkt2 : Δ2 ⊢[PRAAx] k2 ≐ s2 + (p2 + one) * t2 := by
          have hs := wk2 hs_le_t_ord
          simpa only [k2, s2, p2, t2, sh2, Syn.shift, Fm.shift, Fm.subst_eq, PTm.subst_add, PTm.subst_mul,
            PTm.subst_succ, PTm.subst_zero] using hs
        have heq2 : Δ2 ⊢[PRAAx] r0SingleFormEq φ p2 G2 R2 S2 Z2 H2 A₀2 I2 S₁2 y2 a2 L2 := by
          have hs := wk2 heq'
          simpa only [p2, G2, R2, S2, Z2, H2, A₀2, I2, S₁2, y2, a2, L2, sh2, Syn.shift, Fm.shift,
            subst_r0SingleFormEq] using hs
        have hord_a2 : Δ2 ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift s2) ⟶ lt (var 0) (Syn.shift I2) ⟶
            dvd (Syn.shift p2) (entry (Syn.shift a2) (var 0))) := by
          have hs := wk2 hord_a'
          simp only [Fm.shift, Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_ap2, subst_entry,
            PTm.subst_zero, Syn.subst_var, up_zero, Syn.subst_up_shift] at hs
          exact hs
        have hord_row_2 : ∀ (w : PTm (n + 3)), (Δ2 ⊢[PRAAx] le one w) → (Δ2 ⊢[PRAAx] lt w H2) →
            (Δ2 ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t2) ⟶ lt (var 0) (Syn.shift I2) ⟶
              dvd (Syn.shift p2) (entry (Syn.shift (entry L2 w)) (var 0)))) := by
          intro w hw1 hwH
          refine .allI (.impI (.impI ?_))
          let Ξ2 := (lt (var 0) (Syn.shift I2) :: lt (var 0) (Syn.shift t2) :: Δ2.map Fm.shift)
          let i : PTm (n + 4) := var 0
          have hit : Ξ2 ⊢[PRAAx] lt i (Syn.shift t2) := Prf.hyp1
          have ht_le_sh : Ξ2 ⊢[PRAAx] le (Syn.shift t2)
              (Search.mu nzRowBody (Syn.shift I2) (pairT (pairT (Syn.shift L2) (Syn.shift p2)) (Syn.shift H2))) := by
            dsimp only [t2, L2, p2, H2, I2, sh2, t]
            unfold Search.mu; simp only [Syn.shift, subst_ap2, subst_pairT]; exact le_refl _
          have hmin := Search.search_minimal (Γ := Ξ2) (f := nzRowBody) (N := Syn.shift I2) (i := i)
            (x := pairT (pairT (Syn.shift L2) (Syn.shift p2)) (Syn.shift H2))
            (lt_of_lt_of_le hit ht_le_sh)
          have hw1' : Ξ2 ⊢[PRAAx] le one (Syn.shift w) := (shift_le_one hw1).wk.wk
          have hwH' : Ξ2 ⊢[PRAAx] lt (Syn.shift w) (Syn.shift H2) := (shift_lt_fm w H2 ▸ hwH.shift).wk.wk
          have hd := dvd_row_of_nzRowBody_ne (Syn.shift L2) (Syn.shift p2) (Syn.shift H2) i (Syn.shift w)
            hmin hw1' hwH'
          rwa [shift_entry_tm L2 w]
        have hlead := r0_single_form_leading_coord p2 I2 S₁2 a2 (entry L2 u) (entry L2 y') s2 t2
          hp_2 hI2_2 hord_a2 (hord_row_2 u hu1 huH) (hord_row_2 y' hy1 hyH) (lt_congr hkt2 (.eqRefl _) hkI2)
        have heq_uv := r0_single_form_at φ p2 G2 R2 S2 Z2 H2 A₀2 I2 S₁2 y2 a2 L2 u y' heq2 hu1 huH hy1 hyH
        have hrem_eq := rem_eq_of_scale_one_eq p2 I2 _ _ k2 heq_uv hkI2
        have hpow_uv : Δ2 ⊢[PRAAx] coeffPower p2 G2 R2 S2 Z2 (rem (p2 * u + y') H2) ≐
            coeffPower p2 G2 R2 S2 Z2 (rem (x2 + y') H2) :=
          coeff_power_congr p2 G2 R2 S2 (.eqRefl Z2) hrem_uv
        have hL_coord : Δ2 ⊢[PRAAx] rem (inst2 (coordAfter φ) (coeffMul p2 G2 R2 S2 A₀2
            (coeffPower p2 G2 R2 S2 Z2 (rem (x2 + y') H2))) (pairT y2 k2)) p2 ≐
            rem (entry a2 s2 * entry (entry L2 u) t2 * entry (entry L2 y') t2) p2 :=
          (congrAp2 remF ((inst2_coordAfter φ _ y2 k2).eqTrans
            (entry_congr (congrInst2 φ (mul_pair_congr p2 G2 R2 S2 (.eqRefl A₀2) hpow_uv.eqSymm)
              (.eqRefl y2)) (.eqRefl k2))) (.eqRefl p2)).eqTrans
            (hrem_eq.eqSymm.eqTrans (congrAp2 remF (entry_congr (.eqRefl _) hkt2) (.eqRefl p2) |>.eqTrans hlead))
        have ha_ent : Δ2 ⊢[PRAAx] entry (sh2 (sh1 aSeq)) x2 ≐ entry (entry L2 u) t2 := by
          dsimp only [sh2, sh1, x2, aSeq, L2, t2, H2, pInv2, u]
          rw [show Syn.shift (Syn.shift (aRowSeq (Syn.shift L_seq) (Syn.shift t) (Syn.shift H) (Syn.shift pInv))) =
            aRowSeq (Syn.shift (Syn.shift (Syn.shift L_seq))) (Syn.shift (Syn.shift (Syn.shift t)))
              (Syn.shift (Syn.shift (Syn.shift H))) (Syn.shift (Syn.shift (Syn.shift pInv))) by
            simp only [Syn.shift, subst_aRowSeq]]
          exact a_row_seq_at _ _ _ _ x2 hxH_2
        have hb_ent : Δ2 ⊢[PRAAx] entry (sh2 (sh1 bSeq)) y' ≐ entry (entry L2 y') t2 := by
          dsimp only [sh2, sh1, bSeq, L2, t2, H2]
          rw [show Syn.shift (Syn.shift (bRowSeq (Syn.shift L_seq) (Syn.shift t) (Syn.shift H))) =
            bRowSeq (Syn.shift (Syn.shift (Syn.shift L_seq))) (Syn.shift (Syn.shift (Syn.shift t)))
              (Syn.shift (Syn.shift (Syn.shift H))) by
            simp only [Syn.shift, subst_bRowSeq]]
          exact b_row_seq_at _ _ _ y' hyH
        have hR_prod : Δ2 ⊢[PRAAx] rem (entry a2 s2 * entry (entry L2 u) t2 * entry (entry L2 y') t2) p2 ≐
            rem (entry a2 s2 * entry (sh2 (sh1 aSeq)) x2 * entry (sh2 (sh1 bSeq)) y') p2 :=
          congrAp2 remF (congrMul (congrMul (.eqRefl _) ha_ent.eqSymm) hb_ent.eqSymm) (.eqRefl p2)
        have hfin := hL_coord.eqTrans hR_prod
        have hx2_eq : x2 = (var 1 : PTm (n + 3)) := rfl
        rw [hx2_eq] at hfin
        simpa only [p2, G2, R2, S2, Z2, H2, A₀2, y2, k2, a2, s2, y', sh2, sh1,
          shift_pair_tm, shift_entry_tm] using hfin
    exact (((hcase1.wk.impE hsI0).impE htI0).impE hkI0)
  · -- Case 2: `I ≤ k = s + (p + 1) * t`, so every `k₀ < I` lies strictly below `s + (p + 1) * t`.
      let Γle : List (Fm PTm n) := le I k :: Γ0
      have hwk_le : ∀ {ψ : Fm PTm n}, (Γ0 ⊢[PRAAx] ψ) → (Γle ⊢[PRAAx] ψ) := fun h => h.wk
      have hkI_le : Γle ⊢[PRAAx] le I k := Prf.hyp0
      have hk₀_k : Γle ⊢[PRAAx] lt k₀ k := lt_of_lt_of_le (hwk_le hk₀_w) hkI_le
      have hex_pair : Γle ⊢[PRAAx] _ := exists_nonzero_pair_sum_mod H r₀ (hwk_le hH3) (hwk_le hr₀_w)
      refine Prf.exE hex_pair ?_
      let exF : Fm PTm (n + 1) := Fm.ex (le one (var 1) ⋏ lt (var 1) (Syn.shift (Syn.shift H)) ⋏
        le one (var 0) ⋏ lt (var 0) (Syn.shift (Syn.shift H)) ⋏
        rem (var 1 + var 0) (Syn.shift (Syn.shift H)) ≐ Syn.shift (Syn.shift r₀))
      refine Prf.exE (Prf.hyp0 : (exF :: Γle.map Fm.shift) ⊢[PRAAx] exF) ?_
      let sh2 : PTm n → PTm (n + 2) := fun z => Syn.shift (Syn.shift z)
      let bodyF : Fm PTm (n + 2) := le one (var 1) ⋏ lt (var 1) (sh2 H) ⋏
        le one (var 0) ⋏ lt (var 0) (sh2 H) ⋏ rem (var 1 + var 0) (sh2 H) ≐ sh2 r₀
      let Δp : List (Fm PTm (n + 2)) := bodyF :: (exF :: Γle.map Fm.shift).map Fm.shift
      have hwk2 : ∀ {ψ : Fm PTm n}, (Γle ⊢[PRAAx] ψ) → (Δp ⊢[PRAAx] ψ.shift.shift) := fun h => h.shift.wk.shift.wk
      let x : PTm (n + 2) := var 1
      let v : PTm (n + 2) := var 0
      have hx1 : Δp ⊢[PRAAx] le one x := Prf.hyp0.andE₁
      have hxH : Δp ⊢[PRAAx] lt x (sh2 H) := Prf.hyp0.andE₂.andE₁
      have hv1 : Δp ⊢[PRAAx] le one v := Prf.hyp0.andE₂.andE₂.andE₁
      have hvH : Δp ⊢[PRAAx] lt v (sh2 H) := Prf.hyp0.andE₂.andE₂.andE₂.andE₁
      have hxy : Δp ⊢[PRAAx] rem (x + v) (sh2 H) ≐ sh2 r₀ := Prf.hyp0.andE₂.andE₂.andE₂.andE₂
      have hp_2 : Δp ⊢[PRAAx] prime (sh2 p) := by
        have hs := hwk2 (hwk_le hp_w)
        rwa [shift_prime, shift_prime] at hs
      have hH2_2 : Δp ⊢[PRAAx] le two (sh2 H) := (shift_le_two (shift_le_two (hwk_le hH2)).wk).wk
      have hI2_2 : Δp ⊢[PRAAx] le two (sh2 I) := (shift_le_two (shift_le_two (hwk_le hI_w)).wk).wk
      have hferm2 : Δp ⊢[PRAAx] rem (sh2 p * sh2 pInv) (sh2 H) ≐ one := by
        have hs := hwk2 (hwk_le hferm)
        simpa only [sh2, Syn.shift, Fm.shift, Fm.subst_eq, subst_ap2, PTm.subst_mul, PTm.subst_succ,
          PTm.subst_zero] using hs
      have heq2 : Δp ⊢[PRAAx] r0SingleFormEq φ (sh2 p) (sh2 G) (sh2 R) (sh2 S) (sh2 Z) (sh2 H)
          (sh2 A₀) (sh2 I) (sh2 S₁) (sh2 y) (sh2 a) (sh2 L_seq) := by
        have hs := hwk2 (hwk_le heq)
        simpa only [sh2, Syn.shift, Fm.shift, subst_r0SingleFormEq] using hs
      have hk₀_2 : Δp ⊢[PRAAx] lt (sh2 k₀) (sh2 I) := by
        have hs := hwk2 (hwk_le hk₀_w)
        rwa [shift_lt_fm, shift_lt_fm] at hs
      have hjk_2 : Δp ⊢[PRAAx] lt (sh2 k₀) (sh2 s + (sh2 p + one) * sh2 t) := by
        have hs := hwk2 hk₀_k
        simpa only [k, sh2, Syn.shift, Fm.shift, subst_lt, PTm.subst_add, PTm.subst_mul, PTm.subst_succ,
          PTm.subst_zero] using hs
      have hnz2 : Δp ⊢[PRAAx] neg (dvd (sh2 p) (entry (inst2 φ (coeffMul (sh2 p) (sh2 G) (sh2 R) (sh2 S)
          (sh2 A₀) (coeffPower (sh2 p) (sh2 G) (sh2 R) (sh2 S) (sh2 Z) (sh2 r₀))) (sh2 y)) (sh2 k₀))) := by
        have hs := hwk2 (hwk_le hnz_w)
        simpa only [neg, dvd, sh2, Syn.shift, Fm.shift, Fm.subst_imp, Fm.subst_bot, Fm.subst_eq, subst_ap2,
          subst_entry, subst_inst2, subst_coeffMul, subst_coeffPower, PTm.subst_zero] using hs
      let u : PTm (n + 2) := rem (sh2 pInv * x) (sh2 H)
      have hu1 : Δp ⊢[PRAAx] le one u := inv_unit_ge_one (sh2 p) (sh2 H) (sh2 pInv) x hH2_2 hferm2 hx1 hxH
      have huH : Δp ⊢[PRAAx] lt u (sh2 H) := inv_unit_lt (sh2 H) (sh2 pInv) x (le_trans Common.one_le_two hH2_2)
      have hrem_r₀ : Δp ⊢[PRAAx] rem (sh2 p * u + v) (sh2 H) ≐ sh2 r₀ :=
        (inv_unit_shift_rem (sh2 p) (sh2 H) (sh2 pInv) x v hH2_2 hferm2).eqTrans hxy
      have hord_a2 := hord_a_aux (Γ := Δp) (sh2 p) (sh2 I) (sh2 a)
      have hord_u2 := hord_L_aux (sh2 L_seq) (sh2 p) (sh2 H) (sh2 I) u hu1 huH
      have hord_v2 := hord_L_aux (sh2 L_seq) (sh2 p) (sh2 H) (sh2 I) v hv1 hvH
      have hord_a2' : Δp ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (sh2 s)) ⟶ lt (var 0) (Syn.shift (sh2 I)) ⟶
          dvd (Syn.shift (sh2 p)) (entry (Syn.shift (sh2 a)) (var 0))) := by
        have hs_eq : sh2 s = Search.mu nzCoordBody (sh2 I) (pairT (sh2 a) (sh2 p)) := by
          dsimp only [sh2, s]; unfold Search.mu; simp only [Syn.shift, subst_ap2, subst_pairT]
        rwa [hs_eq]
      have hord_u2' : Δp ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (sh2 t)) ⟶ lt (var 0) (Syn.shift (sh2 I)) ⟶
          dvd (Syn.shift (sh2 p)) (entry (Syn.shift (entry (sh2 L_seq) u)) (var 0))) := by
        have ht_eq : sh2 t = Search.mu nzRowBody (sh2 I) (pairT (pairT (sh2 L_seq) (sh2 p)) (sh2 H)) := by
          dsimp only [sh2, t]; unfold Search.mu; simp only [Syn.shift, subst_ap2, subst_pairT]
        rwa [ht_eq]
      have hord_v2' : Δp ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (sh2 t)) ⟶ lt (var 0) (Syn.shift (sh2 I)) ⟶
          dvd (Syn.shift (sh2 p)) (entry (Syn.shift (entry (sh2 L_seq) v)) (var 0))) := by
        have ht_eq : sh2 t = Search.mu nzRowBody (sh2 I) (pairT (pairT (sh2 L_seq) (sh2 p)) (sh2 H)) := by
          dsimp only [sh2, t]; unfold Search.mu; simp only [Syn.shift, subst_ap2, subst_pairT]
        rwa [ht_eq]
      have hM0 := r0_single_form_below_zero (sh2 p) (sh2 I) (sh2 S₁) (sh2 a) (entry (sh2 L_seq) u)
        (entry (sh2 L_seq) v) (sh2 s) (sh2 t) (sh2 k₀) hp_2 hI2_2 hord_a2' hord_u2' hord_v2' hk₀_2 hjk_2
      exact r0_single_form_zero_contra φ (sh2 p) (sh2 G) (sh2 R) (sh2 S) (sh2 Z) (sh2 H) (sh2 A₀) (sh2 I)
        (sh2 S₁) (sh2 y) (sh2 a) (sh2 L_seq) (sh2 r₀) (sh2 k₀) u v
        heq2 hk₀_2 hnz2 hu1 huH hv1 hvH hrem_r₀ hM0

/-- Coordinatewise reduction modulo `p` truncated to length `I`, `B ↦ coeffScale p I one B`,
with parameter `pairT p I`. -/
def prefixMapBody : PTm 2 := coeffScale (fstT (var 1)) (sndT (var 1)) one (var 0)

/-- Evaluating `prefixMapBody B (pairT p I)` yields `coeffScale p I one B`. -/
theorem inst2_prefixMapBody (p I B : PTm n) :
    Γ ⊢[PRAAx] inst2 prefixMapBody B (pairT p I) ≐ coeffScale p I one B := by
  simp only [prefixMapBody, inst2, subst_coeffScale, subst_fstT, subst_sndT, PTm.subst_succ,
    PTm.subst_zero, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (coeffScale (var 0) (var 1) one (var 2) : PTm 3)
    with [fst_pair p I, snd_pair p I, .eqRefl B]
    using [subst_coeffScale, PTm.subst_succ, PTm.subst_zero]

/-- For `1 ≤ p` and `I ≤ G`, the prefix truncation `prefixMapBody` (`R_G → R₀ = 𝔽_p[X]/(X^I)`)
is a `ℤ/p`-linear vector map in the sense of `linearVecMapModP`. -/
theorem prefix_linear_vec_map [ModularCoefficients] [CoordinateCoefficients]
    (p G I : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hIG : Γ ⊢[PRAAx] le I G) :
    Γ ⊢[PRAAx] linearVecMapModP prefixMapBody p G I (pairT p I) := by
  refine .allI (.impI ?_)
  ipra_scope k sh Δ1 shifting [p, G, I]
  have hp1' : Δ1 ⊢[PRAAx] le one p' := (shift_le_one hp).wk
  have hkI' : Δ1 ⊢[PRAAx] lt k I' := Prf.hyp0
  have hIG_sh : (le I G).shift = le (Syn.shift I) (Syn.shift G) := by
    simp only [Fm.shift, subst_le]; rfl
  have hIG' : Δ1 ⊢[PRAAx] le I' G' := (hIG_sh ▸ hIG.shift).wk
  have hkG' : Δ1 ⊢[PRAAx] lt k G' := lt_of_lt_of_le hkI' hIG'
  have h0G' : Δ1 ⊢[PRAAx] entry (coeffZero p' G') k ≐ zero := zero_entry_at p' G' k hp1' hkG'
  have heval : ∀ {m : ℕ} {Ξ : List (Fm PTm m)} (pp II kk B : PTm m),
      (Ξ ⊢[PRAAx] le one pp) → (Ξ ⊢[PRAAx] lt kk II) →
      (Ξ ⊢[PRAAx] inst2 (coordAfter prefixMapBody) B (pairT (pairT pp II) kk) ≐ rem (entry B kk) pp) := by
    intro m Ξ pp II kk B _ hkk
    refine (inst2_coordAfter prefixMapBody B (pairT pp II) kk).eqTrans ?_
    refine (entry_congr (inst2_prefixMapBody pp II B) (.eqRefl kk)).eqTrans ?_
    rw [CoordinateCoefficients.coordinate_scale]
    exact (scalar_vector_at pp II one B kk hkk).eqTrans (congrAp2 remF (one_mul _) (.eqRefl pp))
  refine .andI ?_ (.andI ?_ ?_)
  · rw [shift_pair_tm]
    exact (heval p' I' k (coeffZero p' G') hp1' hkI').eqTrans
      ((congrAp2 remF h0G' (.eqRefl p')).eqTrans (rem_zero p'))
  · refine .allI (.allI ?_)
    let sh2 : PTm (n + 1) → PTm (n + 3) := fun z => Syn.shift (Syn.shift z)
    let Δ2 : List (Fm PTm (n + 3)) := Δ1.map Fm.shift |>.map Fm.shift
    let p2 := sh2 p'; let G2 := sh2 G'; let I2 := sh2 I'; let k2 := sh2 k
    let A : PTm (n + 3) := var 1
    let B : PTm (n + 3) := var 0
    have hp1'' : Δ2 ⊢[PRAAx] le one p2 := shift_le_one (shift_le_one hp1')
    have hp_pos'' := Common.pos_of_one_le hp1''
    have hkI'' : Δ2 ⊢[PRAAx] lt k2 I2 := by
      have hs := hkI'.shift.shift
      rwa [shift_lt_fm, shift_lt_fm] at hs
    have hkG'' : Δ2 ⊢[PRAAx] lt k2 G2 := by
      have hs := hkG'.shift.shift
      rwa [shift_lt_fm, shift_lt_fm] at hs
    have hlin'' := coord_functional_linear p2 G2 k2 hp1'' hkG''
    have hadd_c := hlin''.andE₂.andE₁.allE A |>.allE B
    simp only [coordFuncBody, inst2, Fm.subst_eq, subst_ap2, subst_coeffAdd, subst_entry,
      PTm.subst_add, Syn.subst_var, fin1_eq, up_zero, up_succ, Syn.inst_zero, Syn.subst_inst_shift,
      Syn.subst_up_shift, Matrix.cons_val_zero, Matrix.cons_val_succ] at hadd_c
    have hL : Δ2 ⊢[PRAAx] rem (inst2 (coordAfter prefixMapBody) (coeffAdd p2 G2 A B)
        (pairT (pairT p2 I2) k2)) p2 ≐ rem (entry A k2 + entry B k2) p2 :=
      (congrAp2 remF (heval p2 I2 k2 (coeffAdd p2 G2 A B) hp1'' hkI'') (.eqRefl p2)).eqTrans
        ((rem_idem hp1'').eqTrans hadd_c)
    have heA := heval p2 I2 k2 A hp1'' hkI''
    have heB := heval p2 I2 k2 B hp1'' hkI''
    have hR : Δ2 ⊢[PRAAx] rem (inst2 (coordAfter prefixMapBody) A (pairT (pairT p2 I2) k2) +
        inst2 (coordAfter prefixMapBody) B (pairT (pairT p2 I2) k2)) p2 ≐
        rem (entry A k2 + entry B k2) p2 :=
      rem_add_congr hp_pos'' ((congrAp2 remF heA (.eqRefl p2)).eqTrans (rem_idem hp1''))
        ((congrAp2 remF heB (.eqRefl p2)).eqTrans (rem_idem hp1''))
    have hfin := hL.eqTrans hR.eqSymm
    simpa only [p2, G2, I2, k2, sh2, shift_pair_tm] using hfin
  · refine .allI (.allI ?_)
    let sh2 : PTm (n + 1) → PTm (n + 3) := fun z => Syn.shift (Syn.shift z)
    let Δ2 : List (Fm PTm (n + 3)) := Δ1.map Fm.shift |>.map Fm.shift
    let p2 := sh2 p'; let G2 := sh2 G'; let I2 := sh2 I'; let k2 := sh2 k
    let c : PTm (n + 3) := var 1
    let B : PTm (n + 3) := var 0
    have hp1'' : Δ2 ⊢[PRAAx] le one p2 := shift_le_one (shift_le_one hp1')
    have hp_pos'' := Common.pos_of_one_le hp1''
    have hkI'' : Δ2 ⊢[PRAAx] lt k2 I2 := by
      have hs := hkI'.shift.shift
      rwa [shift_lt_fm, shift_lt_fm] at hs
    have hkG'' : Δ2 ⊢[PRAAx] lt k2 G2 := by
      have hs := hkG'.shift.shift
      rwa [shift_lt_fm, shift_lt_fm] at hs
    have hlin'' := coord_functional_linear p2 G2 k2 hp1'' hkG''
    have hsc_c := hlin''.andE₂.andE₂.allE c |>.allE B
    simp only [coordFuncBody, inst2, Fm.subst_eq, subst_ap2, subst_coeffScale, subst_entry,
      PTm.subst_mul, Syn.subst_var, fin1_eq, up_zero, up_succ, Syn.inst_zero, Syn.subst_inst_shift,
      Syn.subst_up_shift, Matrix.cons_val_zero, Matrix.cons_val_succ] at hsc_c
    have hL : Δ2 ⊢[PRAAx] rem (inst2 (coordAfter prefixMapBody) (coeffScale p2 G2 c B)
        (pairT (pairT p2 I2) k2)) p2 ≐ rem (c * entry B k2) p2 :=
      (congrAp2 remF (heval p2 I2 k2 (coeffScale p2 G2 c B) hp1'' hkI'') (.eqRefl p2)).eqTrans
        ((rem_idem hp1'').eqTrans hsc_c)
    have heB := heval p2 I2 k2 B hp1'' hkI''
    have hR : Δ2 ⊢[PRAAx] rem (c * inst2 (coordAfter prefixMapBody) B (pairT (pairT p2 I2) k2)) p2 ≐
        rem (c * entry B k2) p2 :=
      rem_mul_congr_both hp_pos'' (.eqRefl (rem c p2))
        ((congrAp2 remF heB (.eqRefl p2)).eqTrans (rem_idem hp1''))
    have hfin := hL.eqTrans hR.eqSymm
    simpa only [p2, G2, I2, k2, sh2, shift_pair_tm] using hfin

/-- First-visible-coefficient obstruction specialized to the canonical prefix truncation map
`prefixMapBody` (`coeffScale p I one ·`). -/
theorem first_visible_prefix_obstruction
    [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
    (p G R S Z H A₀ I S₁ a L_seq r₀ k₀ : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hH : Γ ⊢[PRAAx] prime H)
    (ndpH : Γ ⊢[PRAAx] neg (dvd p H)) (ndHp : Γ ⊢[PRAAx] neg (dvd H (pred p)))
    (hG : Γ ⊢[PRAAx] le one G) (hR : Γ ⊢[PRAAx] lt R (pw p G))
    (hI : Γ ⊢[PRAAx] le two I) (hIG : Γ ⊢[PRAAx] le I G)
    (hsep : Γ ⊢[PRAAx] separatedPowers p G R S Z H)
    (hr₀ : Γ ⊢[PRAAx] lt r₀ H) (hk₀ : Γ ⊢[PRAAx] lt k₀ I)
    (hnz : Γ ⊢[PRAAx] neg (dvd p (entry (inst2 prefixMapBody
      (coeffMul p G R S A₀ (coeffPower p G R S Z r₀)) (pairT p I)) k₀))) :
    Γ ⊢[PRAAx] neg (r0SingleFormEq prefixMapBody p G R S Z H A₀ I S₁ (pairT p I) a L_seq) :=
  first_visible_coefficient_obstruction prefixMapBody p G R S Z H A₀ I S₁ (pairT p I) a L_seq r₀ k₀
    hp hH ndpH ndHp hG hR hI hsep (prefix_linear_vec_map p G I (le_trans Common.one_le_two hp.andE₁) hIG)
    hr₀ hk₀ hnz

omit [Coefficients] in
private theorem p3_H5_obstruction_hyps :
    Γ ⊢[PRAAx] prime (three : PTm n) ⋏ prime (num 5) ⋏
      neg (dvd (three : PTm n) (num 5)) ⋏ neg (dvd (num 5 : PTm n) (pred three)) := by
  have h5_eq : Γ ⊢[PRAAx] (num 5 : PTm n) ≐ three * one + two := by
    apply deriveNat; ipra_simps; norm_num
  have h2_3 : Γ ⊢[PRAAx] lt (two : PTm n) three := le_refl (three : PTm n)
  have hrem1 : Γ ⊢[PRAAx] rem (num 5 : PTm n) three ≐ two :=
    (div_mod_unique_at (.eqRefl three) h5_eq h2_3).andE₂
  have nd1 : Γ ⊢[PRAAx] neg (dvd (three : PTm n) (num 5)) :=
    .impI (succ_ne_zero (hrem1.wk.eqSymm.eqTrans Prf.hyp0))
  have hp2 : Γ ⊢[PRAAx] pred (three : PTm n) ≐ two := pred_succ two
  have h5_pos : Γ ⊢[PRAAx] (num 5 : PTm n) ≐ succ (num 4) := by
    apply deriveNat; ipra_simps; norm_num
  have h5_lt : Γ ⊢[PRAAx] succ (two : PTm n) + two ≐ num 5 := by
    apply deriveNat; ipra_simps; norm_num
  have h2_5 : Γ ⊢[PRAAx] lt (two : PTm n) (num 5) :=
    le_congr (.eqRefl (succ two)) h5_lt (le_add_right (succ two) two)
  have hrem2 : Γ ⊢[PRAAx] rem (pred (three : PTm n)) (num 5) ≐ two :=
    (congrAp2 remF hp2 (.eqRefl (num 5))).eqTrans (Division.div_mod_of_lt h5_pos h2_5).andE₂
  have nd2 : Γ ⊢[PRAAx] neg (dvd (num 5 : PTm n) (pred three)) :=
    .impI (succ_ne_zero (hrem2.wk.eqSymm.eqTrans Prf.hyp0))
  exact .andI prime_three (.andI prime_five (.andI nd1 nd2))

omit [Coefficients] in
private theorem lt_four_of_mul_four (I G N : PTm n)
    (hI : Γ ⊢[PRAAx] le one I) (hGI : Γ ⊢[PRAAx] I * four ≐ G) (sizeG : Γ ⊢[PRAAx] lt (succ G) N) :
    Γ ⊢[PRAAx] lt four N :=
  lt_of_le_of_lt (le_trans (le_congr (one_mul four) hGI (mul_le_mul_right four hI)) (le_succ_self G)) sizeG

/-- Unconditional 4-site (`p = 3, H = 5, d = 4`) single-row rank-1 obstruction modulo `3` for any
`ℤ/3`-linear functional `f` having a visible nonzero entry on `A₀ · Z_I^{r₀}`. -/
theorem four_site_functional_obstruction_p3_H5
    [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
    (f : PTm 2) (G N I_t T S₀ m A₀ y r₀ w aSeq bSeq : PTm n)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I_t * four ≐ G)
    (hI_t : Γ ⊢[PRAAx] le one I_t) (sizeG : Γ ⊢[PRAAx] lt (succ G) N)
    (hm : Γ ⊢[PRAAx] le I_t (pw three m))
    (hlin :
      let p := (three : PTm n)
      Γ ⊢[PRAAx] linearFunctionalModP f p G y)
    (hr₀ : Γ ⊢[PRAAx] lt r₀ (num 5))
    (hnz :
      let p := (three : PTm n)
      let A := cyclotomic5Seq N
      let Z_k := basis p four one
      let rI := generatorRelation p G (substitutionVector p G N A I_t (coeffZero p G))
      let w_I := coeffPower p G rI T (basis p G one) (pw p m)
      let Z_I := packedEval p G rI T w_I four Z_k
      Γ ⊢[PRAAx] neg (dvd p (inst2 f (coeffMul p G rI T A₀ (coeffPower p G rI T Z_I r₀)) y))) :
    let p := (three : PTm n)
    let A := cyclotomic5Seq N
    let Z_k := basis p four one
    let rI := generatorRelation p G (substitutionVector p G N A I_t (coeffZero p G))
    let w_I := coeffPower p G rI T (basis p G one) (pw p m)
    let Z_I := packedEval p G rI T w_I four Z_k
    Γ ⊢[PRAAx] neg (outerRowModP f p G rI T Z_I (num 5) A₀ y w aSeq bSeq) := by
  have hy := p3_H5_obstruction_hyps (n := n) (Γ := Γ)
  have h4N := lt_four_of_mul_four I_t G N hI_t hGI sizeG
  have h3_1 : Γ ⊢[PRAAx] le one (three : PTm n) := le_trans Common.one_le_two prime_three.andE₁
  have hG1 := le_trans Common.one_le_two hG
  have hR := generator_relation_lt three G
    (substitutionVector three G N (cyclotomic5Seq N) I_t (coeffZero three G)) h3_1
  have h4_2 : Γ ⊢[PRAAx] le two (four : PTm n) := le_trans (le_succ_self two) (le_succ_self three)
  have hsep := tower_residue_separated_powers three G N (cyclotomic5Seq N) I_t four T S₀ m (num 5)
    (basis three four one) prime_three hG hGI hI_t sizeG h4_2
    (monic_word_seq_top three four (num 40) N h4N)
    (monic_word_seq_high_dvd three four (num 40) N three)
    hm (cyclotomic5_separated_powers N S₀ h4N)
  exact single_row_functional_not_rank_one f three G _ T _ (num 5) A₀ y r₀ w aSeq bSeq
    hy.andE₁ hy.andE₂.andE₁ hy.andE₂.andE₂.andE₁ hy.andE₂.andE₂.andE₂
    hG1 hR hsep hlin hr₀ hnz

/-- Unconditional 4-site (`p = 3, H = 5, d = 4`) first-visible-coordinate rank-1 obstruction
in `R₀ = 𝔽₃[X]/(X^I_v)` for any `ℤ/3`-linear vector map `φ`. -/
theorem four_site_first_visible_obstruction_p3_H5
    [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
    (φ : PTm 2) (G N I_t T S₀ m A₀ I_v S₁ y a L_seq r₀ k₀ : PTm n)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I_t * four ≐ G)
    (hI_t : Γ ⊢[PRAAx] le one I_t) (sizeG : Γ ⊢[PRAAx] lt (succ G) N)
    (hm : Γ ⊢[PRAAx] le I_t (pw three m)) (hI_v : Γ ⊢[PRAAx] le two I_v)
    (hlin : Γ ⊢[PRAAx] linearVecMapModP φ three G I_v y)
    (hr₀ : Γ ⊢[PRAAx] lt r₀ (num 5)) (hk₀ : Γ ⊢[PRAAx] lt k₀ I_v)
    (hnz :
      let p := (three : PTm n)
      let A := cyclotomic5Seq N
      let Z_k := basis p four one
      let rI := generatorRelation p G (substitutionVector p G N A I_t (coeffZero p G))
      let w_I := coeffPower p G rI T (basis p G one) (pw p m)
      let Z_I := packedEval p G rI T w_I four Z_k
      Γ ⊢[PRAAx] neg (dvd p (entry (inst2 φ (coeffMul p G rI T A₀ (coeffPower p G rI T Z_I r₀)) y) k₀))) :
    let p := (three : PTm n)
    let A := cyclotomic5Seq N
    let Z_k := basis p four one
    let rI := generatorRelation p G (substitutionVector p G N A I_t (coeffZero p G))
    let w_I := coeffPower p G rI T (basis p G one) (pw p m)
    let Z_I := packedEval p G rI T w_I four Z_k
    Γ ⊢[PRAAx] neg (r0SingleFormEq φ p G rI T Z_I (num 5) A₀ I_v S₁ y a L_seq) := by
  have hy := p3_H5_obstruction_hyps (n := n) (Γ := Γ)
  have h4N := lt_four_of_mul_four I_t G N hI_t hGI sizeG
  have h3_1 : Γ ⊢[PRAAx] le one (three : PTm n) := le_trans Common.one_le_two prime_three.andE₁
  have hG1 := le_trans Common.one_le_two hG
  have hR := generator_relation_lt three G
    (substitutionVector three G N (cyclotomic5Seq N) I_t (coeffZero three G)) h3_1
  have h4_2 : Γ ⊢[PRAAx] le two (four : PTm n) := le_trans (le_succ_self two) (le_succ_self three)
  have hsep := tower_residue_separated_powers three G N (cyclotomic5Seq N) I_t four T S₀ m (num 5)
    (basis three four one) prime_three hG hGI hI_t sizeG h4_2
    (monic_word_seq_top three four (num 40) N h4N)
    (monic_word_seq_high_dvd three four (num 40) N three)
    hm (cyclotomic5_separated_powers N S₀ h4N)
  exact first_visible_coefficient_obstruction φ three G _ T _ (num 5) A₀ I_v S₁ y a L_seq r₀ k₀
    hy.andE₁ hy.andE₂.andE₁ hy.andE₂.andE₂.andE₁ hy.andE₂.andE₂.andE₂
    hG1 hR hI_v hsep hlin hr₀ hk₀ hnz

/-- Unconditional 4-site (`p = 3, H = 5, d = 4`) prefix-truncation impossibility for unit scalar
`A₀ = 1` over `R₀ = 𝔽₃[X]/(X^I_v)` with `I_v ≤ G`: no rank-1 single form `a · L_u^3 · L_v` in `R₀`
can match the prefix truncation of the cyclotomic row `Z_I^{3 u + v}`. -/
theorem four_site_prefix_unit_obstruction_p3_H5
    [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
    (G N I_t T S₀ m I_v S₁ a L_seq : PTm n)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I_t * four ≐ G)
    (hI_t : Γ ⊢[PRAAx] le one I_t) (sizeG : Γ ⊢[PRAAx] lt (succ G) N)
    (hm : Γ ⊢[PRAAx] le I_t (pw three m))
    (hI_v : Γ ⊢[PRAAx] le two I_v) (hIG : Γ ⊢[PRAAx] le I_v G) :
    let p := (three : PTm n)
    let A := cyclotomic5Seq N
    let Z_k := basis p four one
    let rI := generatorRelation p G (substitutionVector p G N A I_t (coeffZero p G))
    let w_I := coeffPower p G rI T (basis p G one) (pw p m)
    let Z_I := packedEval p G rI T w_I four Z_k
    Γ ⊢[PRAAx] neg (r0SingleFormEq prefixMapBody p G rI T Z_I (num 5) (coeffUnit p G rI T) I_v S₁
      (pairT p I_v) a L_seq) := by
  intro p A Z_k rI w_I Z_I
  have h3_2 := (prime_three (n := n) (Γ := Γ)).andE₁
  have h3_1 : Γ ⊢[PRAAx] le one p := le_trans Common.one_le_two h3_2
  have hG1 := le_trans Common.one_le_two hG
  have hIv1 := le_trans Common.one_le_two hI_v
  have hR : Γ ⊢[PRAAx] lt rI (pw p G) :=
    generator_relation_lt p G (substitutionVector p G N A I_t (coeffZero p G)) h3_1
  have h5_1 : Γ ⊢[PRAAx] succ (zero : PTm n) + num 4 ≐ num 5 := by apply deriveNat; ipra_simps; norm_num
  have hr₀ : Γ ⊢[PRAAx] lt zero (num 5 : PTm n) :=
    le_congr (.eqRefl (succ zero)) h5_1 (le_add_right (succ zero) (num 4))
  have hk₀ : Γ ⊢[PRAAx] lt zero I_v := lt_of_lt_of_le (le_refl one) hIv1
  have hunit := coord_zero_on_unit p G rI T h3_2 hG1 hR
  have hmul_u : Γ ⊢[PRAAx] coeffMul p G rI T (coeffUnit p G rI T) (coeffPower p G rI T Z_I zero) ≐
      coeffUnit p G rI T :=
    (mul_pair_congr p G rI T (.eqRefl _) (coeff_power_zero p G rI T Z_I)).eqTrans
      (unit_square p G rI T h3_2 hG1 hR)
  have hsc_e : Γ ⊢[PRAAx] entry (inst2 prefixMapBody
      (coeffMul p G rI T (coeffUnit p G rI T) (coeffPower p G rI T Z_I zero)) (pairT p I_v)) zero ≐
      rem (entry (coeffUnit p G rI T) zero) p := by
    refine (entry_congr ((congrInst2 prefixMapBody hmul_u (.eqRefl (pairT p I_v))).eqTrans
      (inst2_prefixMapBody p I_v (coeffUnit p G rI T))) (.eqRefl zero)).eqTrans ?_
    rw [CoordinateCoefficients.coordinate_scale]
    exact (scalar_vector_at p I_v one (coeffUnit p G rI T) zero hk₀).eqTrans
      (congrAp2 remF (one_mul _) (.eqRefl p))
  have hrem1 : Γ ⊢[PRAAx] rem (entry (coeffUnit p G rI T) zero) p ≐ one :=
    (congrAp2 remF hunit.andE₁ (.eqRefl p)).eqTrans
      ((Division.div_mod_of_lt (Common.pos_of_one_le h3_1) h3_2).andE₂)
  have hnz : Γ ⊢[PRAAx] neg (dvd p (entry (inst2 prefixMapBody
      (coeffMul p G rI T (coeffUnit p G rI T) (coeffPower p G rI T Z_I zero)) (pairT p I_v)) zero)) := by
    refine .impI ?_
    have hd1 : _ ⊢[PRAAx] rem (one : PTm n) p ≐ zero :=
      (congrAp2 remF (hsc_e.wk.eqTrans hrem1.wk).eqSymm (.eqRefl p)).eqTrans Prf.hyp0
    have h10 : _ ⊢[PRAAx] (one : PTm n) ≐ zero :=
      (Division.div_mod_of_lt (Common.pos_of_one_le h3_1.wk) h3_2.wk).andE₂.eqSymm.eqTrans hd1
    exact succ_ne_zero h10
  exact four_site_first_visible_obstruction_p3_H5 prefixMapBody G N I_t T S₀ m
    (coeffUnit p G rI T) I_v S₁ (pairT p I_v) a L_seq zero zero
    hG hGI hI_t sizeG hm hI_v (prefix_linear_vec_map p G I_v h3_1 hIG) hr₀ hk₀ hnz

end FirstVisibleCoordinateObstruction

#print axioms cyclic_shift_sum_eq
#print axioms cyclic_tail_sum_mod_p
#print axioms cyclic_minor_sum_collapse
#print axioms cyclic_rank_one_contradiction
#print axioms geom_sum_zero_of_separated
#print axioms linear_functional_sum_mod_p
#print axioms single_row_functional_minors_nonzero
#print axioms single_row_functional_not_rank_one
#print axioms r0_generator_nilpotent
#print axioms r0_generator_power_zero_of_ge
#print axioms r0_basis_mul_lt
#print axioms r0_basis_mul_ge
#print axioms r0_mul_power_coord_zero
#print axioms r0_mul_power_coord_shift
#print axioms coeff_sum_split
#print axioms r0_tail_at
#print axioms r0_split_order
#print axioms r0_single_form_factor
#print axioms r0_single_form_below_zero
#print axioms r0_single_form_leading_coord
#print axioms prime_ge_three_of_obstruction
#print axioms first_visible_coefficient_obstruction
#print axioms inst2_prefixMapBody
#print axioms prefix_linear_vec_map
#print axioms first_visible_prefix_obstruction
#print axioms four_site_functional_obstruction_p3_H5
#print axioms four_site_first_visible_obstruction_p3_H5
#print axioms four_site_prefix_unit_obstruction_p3_H5

end LeanProofs.IPRA.Algebra.FiniteSeries

