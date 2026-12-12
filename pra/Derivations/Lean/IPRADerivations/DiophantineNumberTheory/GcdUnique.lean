import IPRADerivations.DiophantineNumberTheory.GcdNormalize
import IPRADerivations.DiophantineNumberTheory.ProjectiveVectorUnique

/-!
# Uniqueness of gcd-primitive representatives in every dimension

Packet: `diophantine-number-theory/diophantine_geometry_ipra`, Lemma `lem:normalize`: "Two such representatives
of the same rational projective point are equal", for natural vectors of any length whose gcd
(`GcdList.gv`) is `1`, without Bézout certificates.

For each index `j`, with `v_i w_j = v_j w_i` for all `i < N`:
* if `v_j = 0` and `w_j ≥ 1`, then every `v_i = 0`, so `gcd(v) = 0`;
* if `v_j ≥ 1` and `w_j = 0`, then every `w_i = 0`, so `gcd(w) = 0`;
* if both are positive, with `h = gcd(v_j, w_j)`, `v_j = h a`, `w_j = h b`, `gcd(a, b) = 1`: `a w_i = b v_i`, so `a`
  divides every `v_i` (`Coprime.gauss`), hence `gcd(v) = 1`, so `a = 1`; symmetrically `b = 1`.

* `index_eq`: the per-index argument; `vector_unique_gcd`: `v = w`.
-/

namespace LeanProofs.IPRA.DiophantineNumberTheory.GcdUnique

open_ipra exports
open LeanProofs.IPRA.DiophantineNumberTheory.GcdList (gv gv_greatest)
open LeanProofs.IPRA.DiophantineNumberTheory.GcdNormalize (gv_all_zero)
open LeanProofs.IPRA.DiophantineNumberTheory.ProjectiveVectorUnique (propJ propAll propJ_symm shift_mul2)
open LeanProofs.IPRA.Combinatorics.BinomialIdentities (mul_cancel)

variable {k : ℕ} {Γ : List (Fm PTm k)}

theorem sh {a b : PTm k} (h : Γ ⊢[PRAAx] a ≐ b) : Γ.map Fm.shift ⊢[PRAAx] Syn.shift a ≐ Syn.shift b := h.shift

theorem sh_inst {V : PTm 2} {j x : PTm k} : Syn.shift (inst2 V j x) = inst2 V (Syn.shift j) (Syn.shift x) :=
  subst_inst2 _ _ _ _

theorem shift_succ' (t : PTm k) : Syn.shift (succ t) = succ (Syn.shift t) := by simp [Syn.shift]
theorem shift_pred' (t : PTm k) : Syn.shift (pred t) = pred (Syn.shift t) := by simp [Syn.shift]
theorem shift_gcd' (a b : PTm k) : Syn.shift (gcd a b) = gcd (Syn.shift a) (Syn.shift b) := by
  unfold Syn.shift; rw [subst_ex2, ConciseIPRA.PTm.subst_succ]
theorem shift_one' : Syn.shift (one : PTm k) = one := by simp [Syn.shift]
theorem shift_zero' : Syn.shift (zero : PTm k) = zero := by simp [Syn.shift]

theorem sh_pos {V : PTm 2} {j x : PTm k} (h : Γ ⊢[PRAAx] inst2 V j x ≐ succ (pred (inst2 V j x))) :
    Γ.map Fm.shift ⊢[PRAAx] inst2 V (Syn.shift j) (Syn.shift x) ≐ succ (pred (inst2 V (Syn.shift j) (Syn.shift x))) := by
  simpa only [shift_succ', shift_pred', sh_inst] using sh h

/-- If `w_j ≥ 1` and `v_j = 0`, every `v_i` vanishes. -/
theorem all_zero_of {V W : PTm 2} {j N x : PTm k} (hp : Γ ⊢[PRAAx] propJ V W j N x)
    (hv0 : Γ ⊢[PRAAx] inst2 V j x ≐ zero) (hw : Γ ⊢[PRAAx] inst2 W j x ≐ succ (pred (inst2 W j x))) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ inst2 V (var 0) (Syn.shift x) ≐ zero) := by
  refine .allI (.impI ?_)
  have e := natEq (Prf.impE hp.allOpen.wk Prf.hyp0)
  have z' := natEq (show (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx]
    inst2 V (Syn.shift j) (Syn.shift x) ≐ zero by simpa only [sh_inst, shift_zero'] using (sh hv0).wk)
  refine mul_cancel ((sh_pos hw).wk (ψ := lt (var 0) (Syn.shift N))) ?_
  ipra_lc -e + 𝔞 (inst2 W (var 0) (Syn.shift x)) * z'

/-- The per-index argument: `w_j = v_j`. -/
theorem index_eq {V W : PTm 2} {j N x : PTm k} (hp : Γ ⊢[PRAAx] propJ V W j N x)
    (hv1 : Γ ⊢[PRAAx] gv V N x ≐ one) (hw1 : Γ ⊢[PRAAx] gv W N x ≐ one) :
    Γ ⊢[PRAAx] inst2 W j x ≐ inst2 V j x := by
  refine .orE (zero_or_succ (inst2 V j x))
    (.orE (zero_or_succ (inst2 W j x)) (Prf.hyp0.eqTrans Prf.hyp1.eqSymm)
      (succ_ne_zero' _ (hv1.wk.wk.eqSymm.eqTrans (gv_all_zero V (all_zero_of hp.wk.wk Prf.hyp1 Prf.hyp0)))))
    (.orE (zero_or_succ (inst2 W j x))
      (succ_ne_zero' _ (hw1.wk.wk.eqSymm.eqTrans (gv_all_zero W (all_zero_of (propJ_symm hp.wk.wk) Prf.hyp0 Prf.hyp1)))) ?_)
  let E := (inst2 W j x ≐ succ (pred (inst2 W j x))) :: (inst2 V j x ≐ succ (pred (inst2 V j x))) :: Γ
  have hw : E ⊢[PRAAx] inst2 W j x ≐ succ (pred (inst2 W j x)) := Prf.hyp0
  have hv' : E ⊢[PRAAx] inst2 V j x ≐ succ (pred (inst2 V j x)) := Prf.hyp1
  have hh := gcd_pos (B := inst2 W j x) hv'
  have hd := gcd_dvd' (b := inst2 W j x) hv'
  have eA := eq_of_dvd' hh hd.andE₁; have eB := eq_of_dvd' hh hd.andE₂
  have pa := pos_of_eq_mul hv' eA; have pb := pos_of_eq_mul hw eB
  have cab := coprime_quotients (c := inst2 W j x) hv'
  have dv (A B : PTm k) (U U' : PTm 2) (hA : E ⊢[PRAAx] A ≐ succ (pred A)) (hAB : E ⊢[PRAAx] gcd A B ≐ one)
      (hc : E ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
        Syn.shift A * inst2 U' (var 0) (Syn.shift x) ≐ Syn.shift B * inst2 U (var 0) (Syn.shift x))) :
      E ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ dvd (succ (Syn.shift (pred A))) (inst2 U (var 0) (Syn.shift x))) := by
    refine .allI (.impI ?_)
    have hA' : (lt (var 0) (Syn.shift N) :: E.map Fm.shift) ⊢[PRAAx] Syn.shift A ≐ succ (Syn.shift (pred A)) := by
      simpa only [shift_succ'] using (sh hA).wk
    have hAB' : (lt (var 0) (Syn.shift N) :: E.map Fm.shift) ⊢[PRAAx] gcd (Syn.shift A) (Syn.shift B) ≐ one := by
      simpa only [shift_gcd', shift_one'] using (sh hAB).wk
    have hApos : (lt (var 0) (Syn.shift N) :: E.map Fm.shift) ⊢[PRAAx] Syn.shift A ≐ succ (pred (Syn.shift A)) := by
      simpa only [shift_succ', shift_pred'] using (sh hA).wk
    exact dvd_congr_left hA' (gauss hApos hAB' (dvd_of_eq' hApos (w := inst2 U' (var 0) (Syn.shift x))
      (Prf.impE hc.allOpen.wk Prf.hyp0).eqSymm))
  have cross : E ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      Syn.shift (quo (inst2 V j x) (gcd (inst2 V j x) (inst2 W j x))) * inst2 W (var 0) (Syn.shift x) ≐
        Syn.shift (quo (inst2 W j x) (gcd (inst2 V j x) (inst2 W j x))) * inst2 V (var 0) (Syn.shift x)) := by
    refine .allI (.impI ?_)
    have e := natEq (Prf.impE (hp.wk.wk : E ⊢[PRAAx] _).allOpen.wk Prf.hyp0)
    have a1 := sh eA; have b1 := sh eB; rw [shift_mul2, sh_inst] at a1 b1
    have hh' : (lt (var 0) (Syn.shift N) :: E.map Fm.shift) ⊢[PRAAx]
        Syn.shift (gcd (inst2 V j x) (inst2 W j x)) ≐ succ (pred (Syn.shift (gcd (inst2 V j x) (inst2 W j x)))) := by
      simpa only [shift_succ', shift_pred'] using (sh hh).wk
    refine mul_cancel hh' ?_
    ipra_lc e -
      𝔞 (inst2 W (var 0) (Syn.shift x)) * natEq (a1.wk : (lt (var 0) (Syn.shift N) :: E.map Fm.shift) ⊢[PRAAx] _) +
      𝔞 (inst2 V (var 0) (Syn.shift x)) * natEq (b1.wk : (lt (var 0) (Syn.shift N) :: E.map Fm.shift) ⊢[PRAAx] _)
  have a1 := eq_one_of_dvd_one pa (dvd_congr_left pa.eqSymm (dvd_congr (hv1.wk.wk : E ⊢[PRAAx] _) (gv_greatest V (dv _ _ V W pa cab cross))))
  have b1 := eq_one_of_dvd_one pb (dvd_congr_left pb.eqSymm (dvd_congr (hw1.wk.wk : E ⊢[PRAAx] _)
    (gv_greatest W (dv _ _ W V pb (gcd_comm_one pb cab) (.allI (.impI (Prf.impE cross.allOpen.wk Prf.hyp0).eqSymm))))))
  ipra_lc natEq eB - natEq eA + 𝔞 (gcd (inst2 V j x) (inst2 W j x)) * (natEq b1 - natEq a1)

/-- `lem:normalize`, uniqueness: two natural vectors with gcd `1` on the same projective point are equal. -/
theorem vector_unique_gcd {V W : PTm 2} {N x : PTm k} (hp : Γ ⊢[PRAAx] propAll V W N x)
    (hv1 : Γ ⊢[PRAAx] gv V N x ≐ one) (hw1 : Γ ⊢[PRAAx] gv W N x ≐ one) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ inst2 W (var 0) (Syn.shift x) ≐ inst2 V (var 0) (Syn.shift x)) :=
  .allI (.impI (index_eq (Prf.impE hp.allOpen.wk Prf.hyp0)
    (by simpa [Fm.shift, Syn.shift] using hv1.shift.wk)
    (by simpa [Fm.shift, Syn.shift] using hw1.shift.wk)))

end LeanProofs.IPRA.DiophantineNumberTheory.GcdUnique
