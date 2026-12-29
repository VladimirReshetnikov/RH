import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTriangularHorner
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHornerIntertwine
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedScalarResidue

/-! # Ring homomorphism, congruence, and scaling laws for packed Horner evaluation

For any modulus `p ≥ 2` (prime or composite):
* `scalarMatrix` preserves `1`, addition, and multiplication (complementing
  `PackedScalarResidue.scalarMatrix_congr` and `scalarMatrix_rem`).
* `horner` preserves congruences modulo `p` on coefficients, commutes with
  any matrix commuting with `W` (using `PackedHornerIntertwine.horner_intertwine`),
  yields mutually commuting matrix polynomials, and preserves coefficient
  addition and scalar multiplication modulo `p`. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m a b W U y z u k l : PTm n} {F G H : PTm 2}

theorem scalarMatrix_one (m : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] scalarMatrix p m one ≐ unit p m := by
  have h1 := le_trans Common.one_le_two hp
  ipra_rw [scalarMatrix_succ, scalarMatrix_zero]
  exact (add_comm m m zero (unit p m) h1).eqTrans (add_zero h1 (unit_lt m h1))

theorem scalarMatrix_add (a b : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] scalarMatrix p m (a + b) ≐
      add p m m (scalarMatrix p m a) (scalarMatrix p m b) := by
  have h1 := le_trans Common.one_le_two hp
  ipra_induct b using [subst_scalarMatrix, subst_add]
  · ipra_rw [IPRA.add_zero, scalarMatrix_zero] using [subst_add]
    exact (add_zero h1 (scalarMatrix_lt m a h1)).eqSymm
  · ipra_step [ih] with [hp] using [subst_scalarMatrix, subst_add]
    have h1' := le_trans Common.one_le_two hp
    ipra_rw [IPRA.add_succ, scalarMatrix_succ, scalarMatrix_succ] using [subst_add]
    exact (add_eq _ _ _ ih (.eqRefl _)).eqTrans
      (add_assoc _ _ _ _ _ h1')

theorem scalarMatrix_mul (a b : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] scalarMatrix p m (a * b) ≐
      mul p m m m (scalarMatrix p m a) (scalarMatrix p m b) := by
  have h1 := le_trans Common.one_le_two hp
  ipra_induct b using [subst_scalarMatrix, subst_mul]
  · ipra_rw [IPRA.mul_zero, scalarMatrix_zero] using [subst_mul]
    exact (mul_zero m m m _ h1).eqSymm
  · ipra_step [ih] with [hp] using [subst_scalarMatrix, subst_mul]
    have h1' := le_trans Common.one_le_two hp
    ipra_rw [IPRA.mul_succ, scalarMatrix_succ] using [subst_mul]
    refine (scalarMatrix_add _ _ hp).eqTrans ?_
    refine (add_eq _ _ _ ih (mul_unit hp (scalarMatrix_lt _ _ h1')).eqSymm).eqTrans ?_
    exact (mul_add _ _ _ _ _ _ h1').eqSymm

theorem horner_one (F : PTm 2) (W y : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] horner F p m W y one ≐ scalarMatrix p m (inst2 F zero y) := by
  ipra_rw [horner_succ, horner_zero]
  unfold hornerStep
  exact (add_eq p m m (mul_zero m m m W hp) (.eqRefl _)).eqTrans
    ((add_comm m m zero _ hp).eqTrans (add_zero hp (scalarMatrix_lt m _ hp)))

theorem horner_congr_rem (F G : PTm 2) (W y z k : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hc : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      rem (inst2 F (var 0) (Syn.shift y)) (Syn.shift p) ≐
      rem (inst2 G (var 0) (Syn.shift z)) (Syn.shift p))) :
    Γ ⊢[PRAAx] horner F p m W y k ≐ horner G p m W z k := by
  ipra_induct_upto k using [subst_horner, subst_inst2, rem]
  · ipra_rw [horner_zero, horner_zero]
  · ipra_step [ih, hlt] with [hp, hc] using [subst_horner, subst_inst2, rem]
    ipra_rw [horner_succ, horner_succ]
    unfold hornerStep
    have hcomp (v : PTm n) :
        Syn.subst (Syn.inst (var 0))
          (Syn.subst (Syn.up (fun i => var i.succ)) (Syn.subst (fun i => var i.succ) v)) =
        Syn.subst (fun i => var i.succ) v := by
      simp only [Syn.subst_subst]
      congr 1
    have hinst := Prf.allE (var 0) hc
    simp only [Fm.subst_imp, subst_lt, Fm.subst_eq, Syn.subst_var, Syn.inst, Fin.cases_zero,
      subst_inst2, subst_ap2, hcomp] at hinst
    exact add_eq _ _ _ (mul_eq _ _ _ _ (.eqRefl _) ih)
      (scalarMatrix_congr _ hp (hinst.impE hlt))

theorem horner_commute_of_commute (F : PTm 2) (y k : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hu : Γ ⊢[PRAAx] lt U (size p m m))
    (hcomm : Γ ⊢[PRAAx] mul p m m m W U ≐ mul p m m m U W) :
    Γ ⊢[PRAAx] mul p m m m (horner F p m W y k) U ≐
      mul p m m m U (horner F p m W y k) :=
  horner_intertwine F y k hp hu hcomm

theorem horner_commute_pair (F G : PTm 2) (y z k l : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hw : Γ ⊢[PRAAx] lt W (size p m m)) :
    Γ ⊢[PRAAx] mul p m m m (horner F p m W y k) (horner G p m W z l) ≐
      mul p m m m (horner G p m W z l) (horner F p m W y k) :=
  horner_commute_of_commute F y k hp
    (horner_lt G m W z l (le_trans Common.one_le_two hp))
    (horner_commute G z l hp hw)

theorem horner_add_coeffs (F G H : PTm 2) (y z u k : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hadd : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      rem (inst2 H (var 0) (Syn.shift u)) (Syn.shift p) ≐
      rem (inst2 F (var 0) (Syn.shift y) + inst2 G (var 0) (Syn.shift z)) (Syn.shift p))) :
    Γ ⊢[PRAAx] horner H p m W u k ≐
      add p m m (horner F p m W y k) (horner G p m W z k) := by
  have h1 := le_trans Common.one_le_two hp
  ipra_induct_upto k using [subst_horner, subst_add, subst_inst2, rem]
  · ipra_rw [horner_zero, horner_zero, horner_zero] using [subst_add]
    exact (add_zero h1 (zero_lt m m h1)).eqSymm
  · ipra_step [ih, hlt] with [hp, hadd] using [subst_horner, subst_add, subst_inst2, rem]
    have h1' := le_trans Common.one_le_two hp
    ipra_rw [horner_succ, horner_succ, horner_succ] using [subst_add]
    unfold hornerStep
    have hcomp (v : PTm n) :
        Syn.subst (Syn.inst (var 0))
          (Syn.subst (Syn.up (fun i => var i.succ)) (Syn.subst (fun i => var i.succ) v)) =
        Syn.subst (fun i => var i.succ) v := by
      simp only [Syn.subst_subst]
      congr 1
    have hinst := Prf.allE (var 0) hadd
    simp only [Fm.subst_imp, subst_lt, Fm.subst_eq, Syn.subst_var, Syn.inst, Fin.cases_zero,
      subst_inst2, subst_ap2, LeanProofs.IPRA.PTm.subst_add, hcomp] at hinst
    have hterm := scalarMatrix_congr (Syn.subst (fun i => var i.succ) m) hp (hinst.impE hlt)
    exact (add_eq _ _ _ ((mul_eq _ _ _ _ (.eqRefl _) ih).eqTrans (mul_add _ _ _ _ _ _ h1'))
      (hterm.eqTrans (scalarMatrix_add _ _ hp))).eqTrans
      (add_exchange _ _ _ _ _ _ h1')

theorem horner_scale_coeffs (F G : PTm 2) (a W y z k : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hw : Γ ⊢[PRAAx] lt W (size p m m))
    (hsc : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      rem (inst2 G (var 0) (Syn.shift z)) (Syn.shift p) ≐
      rem (Syn.shift a * inst2 F (var 0) (Syn.shift y)) (Syn.shift p))) :
    Γ ⊢[PRAAx] horner G p m W z k ≐
      mul p m m m (scalarMatrix p m a) (horner F p m W y k) := by
  have h1 := le_trans Common.one_le_two hp
  ipra_induct_upto k using [subst_horner, subst_mul, subst_scalarMatrix, subst_inst2, rem]
  · ipra_rw [horner_zero, horner_zero] using [subst_mul]
    exact (mul_zero m m m _ h1).eqSymm
  · ipra_step [ih, hlt] with [hp, hw, hsc] using
      [subst_horner, subst_mul, subst_scalarMatrix, subst_inst2, subst_size, rem]
    ipra_scope k sh Δ shifting [p, m, a, W, y, z]
    have h1' := le_trans Common.one_le_two hp
    ipra_rw [horner_succ, horner_succ] using [subst_mul]
    unfold hornerStep
    have hcomp (v : PTm n) :
        Syn.subst (Syn.inst (var 0))
          (Syn.subst (Syn.up (fun i => var i.succ)) (Syn.subst (fun i => var i.succ) v)) =
        sh v := by
      simp only [sh, Syn.shift, Syn.subst_subst]
      congr 1
    have hinst := Prf.allE (var 0) hsc
    simp only [Fm.subst_imp, subst_lt, Fm.subst_eq, Syn.subst_var, Syn.inst, Fin.cases_zero,
      subst_inst2, subst_ap2, LeanProofs.IPRA.PTm.subst_mul, hcomp] at hinst
    have hterm := (scalarMatrix_congr m' hp (hinst.impE hlt)).eqTrans (scalarMatrix_mul a' _ hp)
    have hfst := (mul_eq p' m' m' m' (.eqRefl W') ih).eqTrans
      ((mul_assoc m' m' m' m' W' (scalarMatrix p' m' a') (horner F p' m' W' y' k) h1').eqSymm.eqTrans
        ((mul_eq p' m' m' m' (scalarMatrix_slide a' hp hw).eqSymm
          (.eqRefl (horner F p' m' W' y' k))).eqTrans
          (mul_assoc m' m' m' m' (scalarMatrix p' m' a') W' (horner F p' m' W' y' k) h1')))
    exact (add_eq p' m' m' hfst hterm).eqTrans (mul_add m' m' m' _ _ _ h1').eqSymm

#print axioms scalarMatrix_one
#print axioms scalarMatrix_add
#print axioms scalarMatrix_mul
#print axioms horner_one
#print axioms horner_congr_rem
#print axioms horner_commute_of_commute
#print axioms horner_commute_pair
#print axioms horner_add_coeffs
#print axioms horner_scale_coeffs

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
