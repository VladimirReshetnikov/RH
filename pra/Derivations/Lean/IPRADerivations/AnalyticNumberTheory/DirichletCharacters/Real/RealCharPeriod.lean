import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.Real.RealCharDivisor
import IPRADerivations.AnalyticNumberTheory.Riemann.PrimeCriteria.PowerResidue
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.Totatives
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.RewriteTactics

/-!
# Cancellation of a real character over a complete period

Multiplication by a negative unit permutes the residues and negates the
signed row. The resulting equality of complete sums supplies the common
count in `per_window_le_count`. If the two rows partition the units,
each sum equals half the totient.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_up_shift')
open LeanProofs.IPRA.AnalyticNumberTheory.Euler (lift3 s3 t3 at_pair inst3_s inst3_t)
open LeanProofs.IPRA.AnalyticNumberTheory.PowerResidue (inv inv_spec)
open LeanProofs.IPRA.AnalyticNumberTheory.Totatives (sum_perm)

variable {k : Nat} {Γ : List (Fm PTm k)}

local notation "𝔞" a:max => Groth.ι (Q.mk _ a)

private def inversePart : PTm 2 := inv (var 0) (var 1)
private def unitMap : PTm 2 := LeanProofs.IPRA.fstB (lift3 s3)
private def unitInverseMap : PTm 2 := LeanProofs.IPRA.fstB (lift3 (t3 inversePart))

private theorem inst_inverse_part (a q : PTm k) : inst2 inversePart a q = inv a q := by
  have h : (fun i : Fin 2 => Syn.subst ![a, q] (![var 0, var 1] i)) = ![a, q] := by funext i; fin_cases i <;> rfl
  simp [inst2, inversePart, inv, PowerResidue.bC, PowerResidue.bS, PowerResidue.bT, Bezout.cur, h]

private theorem read_parameter (f : PTm 2) (i x t : PTm k) :
    Γ ⊢[PRAAx] inst2 (LeanProofs.IPRA.sndB f) i (pairT x t) ≐ inst2 f i t := by
  rw [LeanProofs.IPRA.inst2_sndB]
  exact congrInst2 f (.eqRefl _) (snd_pair _ _)

private theorem unit_map_at (i u q t : PTm k) :
    Γ ⊢[PRAAx] inst2 unitMap i (pairT (pairT u q) t) ≐ rem (u * i) q := by
  simp only [unitMap, LeanProofs.IPRA.inst2_fstB]
  exact (congrInst2 (lift3 s3) (.eqRefl _) (fst_pair _ _)).eqTrans
    ((at_pair s3 i u q).eqTrans (by rw [inst3_s]; exact .eqRefl _))

private theorem unit_inverse_map_at (i u q t : PTm k) :
    Γ ⊢[PRAAx] inst2 unitInverseMap i (pairT (pairT u q) t) ≐ rem (inst2 inversePart u q * i) q := by
  simp only [unitInverseMap, LeanProofs.IPRA.inst2_fstB]
  exact (congrInst2 (lift3 (t3 inversePart)) (.eqRefl _) (fst_pair _ _)).eqTrans
    ((at_pair (t3 inversePart) i u q).eqTrans (by rw [inst3_t]; exact .eqRefl _))

private theorem unit_perm_sum (f : PTm 2) {u q : PTm k} (t : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hu : Γ ⊢[PRAAx] gcd u q ≐ one) :
    let y := pairT (pairT u q) t
    Γ ⊢[PRAAx] ap2 (sumF (Permutation.FS (LeanProofs.IPRA.sndB f) unitMap)) q y ≐ ap2 (sumF f) q t := by
  let y := pairT (pairT u q) t
  have hq' := Euler.shift_le_two hq
  have hinv : Γ.map Fm.shift ⊢[PRAAx]
      rem (Syn.shift u * inst2 inversePart (Syn.shift u) (Syn.shift q)) (Syn.shift q) ≐ rem one (Syn.shift q) := by
    rw [inst_inverse_part]
    exact inv_spec hq' (Euler.shift_cop hu)
  refine (sum_perm (f := LeanProofs.IPRA.sndB f) (τ := unitInverseMap) ?_ ?_ ?_).eqTrans (sum_congr_bounded _ _ _ _ q ?_)
  · ipra_enter using [y, shift_pairT]
    ipra_rw [unit_map_at]
    exact Euler.rem_lt hq' _
  · ipra_enter [hx] using [y, shift_pairT]
    refine .andI ?_ ?_
    · ipra_rw [unit_inverse_map_at]
      exact Euler.rem_lt hq'.wk _
    · ipra_rw [unit_map_at, unit_inverse_map_at]
      exact Euler.sigma_tau hq'.wk hinv.wk hx
  · ipra_enter [hx] using [y, shift_pairT]
    ipra_rw [unit_inverse_map_at, unit_map_at]
    exact Euler.tau_sigma hq'.wk hinv.wk hx
  · ipra_enter [hx] using [y, shift_pairT]
    exact read_parameter f _ _ _

private theorem cancel_subst_val {m : Nat} (σ : Fin k → PTm m) (f : ZB) (i z : PTm k) :
    (f.val i z).subst σ = f.val (Syn.subst σ i) (Syn.subst σ z) := by
  simp only [ZB.val, ZT.subst, subst_inst2]

private theorem cancel_subst_mul {m : Nat} (σ : Fin k → PTm m) (χp χm : PTm 2) (q t : PTm k) :
    (realPeriodicMul χp χm q t).subst σ = realPeriodicMul χp χm (Syn.subst σ q) (Syn.subst σ t) := by
  simp only [realPeriodicMul, Fm.subst_all, ZT.subst_eq, ZT.subst_mul, cancel_subst_val, PTm.subst_mul,
    subst_up_shift', subst_pairT, Syn.subst_var, Syn.up_one, Syn.up_zero, Syn.shift_var]
  rfl

private theorem periodic_residue_toZ (χp χm : PTm 2) (i q t : PTm k) :
    ZT.toZ Γ ((realPeriodicBody χp χm).val i (pairT q t)) =
      𝔞 (inst2 χp (rem i q) t) - 𝔞 (inst2 χm (rem i q) t) := by
  simp only [ZB.toZ_val, realPeriodicBody, natEq (perB_at (Γ := Γ) _ i q t)]

/-- A negative unit forces cancellation of the real character over a full period. -/
theorem real_char_period_cancel (χp χm : PTm 2) {u q t : PTm k}
    (hq : Γ ⊢[PRAAx] le two q) (hu : Γ ⊢[PRAAx] gcd u q ≐ one)
    (huq : Γ ⊢[PRAAx] lt u q)
    (hmul : Γ ⊢[PRAAx] realPeriodicMul χp χm q t)
    (hP : Γ ⊢[PRAAx] inst2 χp u t ≐ zero)
    (hM : Γ ⊢[PRAAx] inst2 χm u t ≐ one) :
    Γ ⊢[PRAAx] ap2 (sumF χp) q t ≐ ap2 (sumF χm) q t := by
  let y := pairT (pairT u q) t
  let f : ZB := ⟨LeanProofs.IPRA.sndB χp, LeanProofs.IPRA.sndB χm⟩
  let g : ZB := ⟨Permutation.FS f.pos unitMap, Permutation.FS f.neg unitMap⟩
  have eq := ZB.toZ_sum_congr (Γ := Γ) g (-f) y y q (by
    ipra_enter [hi] with [huq, hP, hM] using [y, shift_pairT]
    let u' := Syn.subst (fun i => var i.succ) u
    let q' := Syn.subst (fun i => var i.succ) q
    let t' := Syn.subst (fun i => var i.succ) t
    let C := lt (var 0) q' :: Γ.map Fm.shift
    have hq' : Γ.map Fm.shift ⊢[PRAAx] le two q' := Euler.shift_le_two hq
    have hmul' : Γ.map Fm.shift ⊢[PRAAx] realPeriodicMul χp χm q' t' := by
      simpa only [q', t', Fm.shift, Syn.shift, cancel_subst_mul] using hmul.shift
    have hu' : C ⊢[PRAAx] rem u' q' ≐ u' := Euler.rem_small hq'.wk huq
    have hi' : C ⊢[PRAAx] rem (var 0) q' ≐ var 0 := Euler.rem_small hq'.wk hi
    have hP0 : C ⊢[PRAAx] inst2 χp u' t' ≐ zero := hP
    have hM1 : C ⊢[PRAAx] inst2 χm u' t' ≐ one := hM
    have a (w : PTm 2) : C ⊢[PRAAx] inst2 (Permutation.FS (LeanProofs.IPRA.sndB w) unitMap) (var 0)
        (pairT (pairT u' q') t') ≐ inst2 w (rem (u' * var 0) q') t' := by
      rw [Permutation.inst2_FS]
      exact (read_parameter w _ _ _).eqTrans (congrInst2 w (unit_map_at _ _ _ _) (.eqRefl _))
    have hm := ZT.toZ_eq (real_periodic_mul_at (Γ := C) χp χm hmul'.wk u' (var 0))
    simp only [ZT.toZ_mul, periodic_residue_toZ, natEq (congrInst2 χp hu' (.eqRefl _)),
      natEq (congrInst2 χm hu' (.eqRefl _)), natEq (congrInst2 χp hi' (.eqRefl _)),
      natEq (congrInst2 χm hi' (.eqRefl _)), natEq hP0, natEq hM1, Q.mk_zero, Q.mk_one, map_zero, map_one] at hm
    apply ZT.derive
    change ZT.toZ C (g.val (var 0) (pairT (pairT u' q') t')) =
      ZT.toZ C ((⟨f.neg, f.pos⟩ : ZB).val (var 0) (pairT (pairT u' q') t'))
    simp only [g, f, ZB.toZ_val, natEq (a χp), natEq (a χm)]
    have rp (w : PTm 2) := natEq (read_parameter (Γ := C) w (var 0) (pairT u' q') t')
    linear_combination hm - rp χm + rp χp)
  have hread (w : PTm 2) : Γ ⊢[PRAAx] ap2 (sumF (LeanProofs.IPRA.sndB w)) q y ≐ ap2 (sumF w) q t := by
    refine sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hi] using [y, shift_pairT]
    exact read_parameter w _ _ _
  rw [ZB.toZ_sum_neg, ZB.toZ_sum, ZB.toZ_sum] at eq
  refine Common.two_mul_cancel ?_
  ipra_lc [g, f, y] eq - natEq (unit_perm_sum (Γ := Γ) χp t hq hu) + natEq (unit_perm_sum (Γ := Γ) χm t hq hu)
    - natEq (hread χp) + natEq (hread χm)

/-- Two rows partitioning the units have mass `φ(q)/2` each if their sums agree. -/
theorem real_char_count_eq_half_totient (χp χm : PTm 2) {q t : PTm k}
    (hs : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      (inst2 χp (var 0) (Syn.shift t) + inst2 χm (var 0) (Syn.shift t) ≐
        eqb (gcd (var 0) (Syn.shift q)) one)))
    (hc : Γ ⊢[PRAAx] ap2 (sumF χp) q t ≐ ap2 (sumF χm) q t) :
    Γ ⊢[PRAAx] ap2 (sumF χm) q t ≐ half (Totient.phi q) := by
  have units : Γ ⊢[PRAAx] ap2 (sumF (addBody χp χm)) q t ≐ Totient.phi q :=
    sum_congr_bounded (addBody χp χm) Totient.totBody t q q
      (by simpa only [inst2_addBody, Totient.inst2_tot] using hs)
  have e : Γ ⊢[PRAAx] Totient.phi q ≐ two * ap2 (sumF χm) q t :=
    units.eqSymm.eqTrans ((sum_add χp χm q t).eqTrans ((congrAdd hc (.eqRefl _)).eqTrans (by ipra_ring)))
  exact Common.two_mul_cancel (e.eqSymm.eqTrans (even_of ((congrAp1 parF e).eqTrans (par_double _))))

/-- The zero argument has matching positive and negative bits when a negative unit exists. -/
theorem real_char_zero_cancel (χp χm : PTm 2) {u q t : PTm k}
    (hq : Γ ⊢[PRAAx] le two q) (huq : Γ ⊢[PRAAx] lt u q)
    (hmul : Γ ⊢[PRAAx] realPeriodicMul χp χm q t)
    (hP : Γ ⊢[PRAAx] inst2 χp u t ≐ zero)
    (hM : Γ ⊢[PRAAx] inst2 χm u t ≐ one) :
    Γ ⊢[PRAAx] inst2 (perB χp) zero (pairT q t) ≐ inst2 (perB χm) zero (pairT q t) := by
  have h := ZT.toZ_eq (real_periodic_mul_at χp χm hmul u zero)
  have ru (f : PTm 2) := natEq ((perB_at (Γ := Γ) f u q t).eqTrans (congrInst2 f (Euler.rem_small hq huq) (.eqRefl _)))
  have r0 (f : PTm 2) := natEq (congrInst2 (perB f) (mul_zero (Γ := Γ) u) (.eqRefl (pairT q t)))
  simp only [ZT.toZ_mul, ZB.toZ_val, realPeriodicBody, r0, ru, natEq hP, natEq hM,
    Q.mk_zero, Q.mk_one, map_zero, map_one] at h
  refine Common.two_mul_cancel ?_
  ipra_lc h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
