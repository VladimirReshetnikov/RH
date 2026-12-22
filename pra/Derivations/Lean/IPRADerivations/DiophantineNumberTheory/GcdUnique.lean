import IPRADerivations.DiophantineNumberTheory.GcdNormalize
import IPRADerivations.DiophantineNumberTheory.ProjectiveVectorUnique

/-!
# Uniqueness of gcd-primitive representatives in every dimension

Packet: `diophantine-number-theory/diophantine_geometry_ipra`, Lemma `lem:normalize`: "Two such representatives
of the same rational projective point are equal", for natural vectors of any length whose gcd
(`GcdList.gv`) is `1`. The input consists of the proportionality and gcd proofs.

For each fixed `j`, `v_j` divides every `w_j v_i` by proportionality. Multiplying Bézout’s
identity by `w_j` and inducting on the length shows that `v_j` divides `w_j gcd(v) = w_j`.
The reverse divisibility follows by symmetry. This argument includes zero coordinates.

* `dvd_mul_gv` gives the scaled common-divisor law for any finite vector.
* `index_eq`: the per-index argument; `vector_unique_gcd`: `v = w`.
-/

namespace LeanProofs.IPRA.DiophantineNumberTheory.GcdUnique

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.GcdList (gv gv_zero gv_succ)
open LeanProofs.IPRA.DiophantineNumberTheory.ProjectiveVectorUnique (propJ propAll propJ_symm)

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
  have z : Γ.map Fm.shift ⊢[PRAAx] inst2 V (Syn.shift j) (Syn.shift x) ≐ zero := by
    simpa only [sh_inst, shift_zero'] using sh hv0
  refine .allI (.impI (mul_eq_cancel_at (sh_pos hw).wk ?_))
  refine (mul_comm _ _).eqTrans ((hp.allOpen.wk.impE Prf.hyp0).eqSymm.eqTrans ?_)
  exact (mul_eq_zero_of_left z.wk).eqTrans (mul_zero _).eqSymm

/-- If `d` divides all entries after multiplication by `m`, it divides `m` times the vector gcd. -/
theorem dvd_mul_gv (f : PTm 2) {d m N x : PTm k}
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      dvd (Syn.shift d) (Syn.shift m * inst2 f (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] dvd d (m * gv f N x) := by
  ipra_qfind_upto N with (dvd (Syn.shift d) (Syn.shift m * gv f (var 0) (Syn.shift x)))
  · exact dvd_congr ((congrMul (.eqRefl m) (gv_zero f x)).eqTrans (mul_zero m)).eqSymm (rem_zero d)
  · exact dvd_congr (congrMul (.eqRefl _) (gv_succ f _ _)).eqSymm
      (Gcd.dvd_mul_gcd Prf.hyp1 h.atBoundedStep)

/-- A primitive vector divides a proportional vector coordinate by coordinate. -/
theorem index_dvd {V W : PTm 2} {j N x : PTm k} (hp : Γ ⊢[PRAAx] propJ V W j N x)
    (hv1 : Γ ⊢[PRAAx] gv V N x ≐ one) : Γ ⊢[PRAAx] dvd (inst2 V j x) (inst2 W j x) := by
  refine dvd_congr ((congrMul (.eqRefl _) hv1).eqTrans (Common.mul_one_right _)) ?_
  refine dvd_mul_gv V (.allI (.impI ?_))
  rw [sh_inst, sh_inst]
  exact dvd_of_multiple ((mul_comm _ _).eqTrans (hp.allOpen.wk.impE Prf.hyp0).eqSymm)

/-- The per-index argument: `w_j = v_j`. -/
theorem index_eq {V W : PTm 2} {j N x : PTm k} (hp : Γ ⊢[PRAAx] propJ V W j N x)
    (hv1 : Γ ⊢[PRAAx] gv V N x ≐ one) (hw1 : Γ ⊢[PRAAx] gv W N x ≐ one) :
    Γ ⊢[PRAAx] inst2 W j x ≐ inst2 V j x :=
  dvd_antisymm (index_dvd (propJ_symm hp) hw1) (index_dvd hp hv1)

/-- `lem:normalize`, uniqueness: two natural vectors with gcd `1` on the same projective point are equal. -/
theorem vector_unique_gcd {V W : PTm 2} {N x : PTm k} (hp : Γ ⊢[PRAAx] propAll V W N x)
    (hv1 : Γ ⊢[PRAAx] gv V N x ≐ one) (hw1 : Γ ⊢[PRAAx] gv W N x ≐ one) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ inst2 W (var 0) (Syn.shift x) ≐ inst2 V (var 0) (Syn.shift x)) :=
  .allI (.impI (index_eq (Prf.impE hp.allOpen.wk Prf.hyp0)
    (by simpa [Fm.shift, Syn.shift] using hv1.shift.wk)
    (by simpa [Fm.shift, Syn.shift] using hw1.shift.wk)))

end LeanProofs.IPRA.DiophantineNumberTheory.GcdUnique
