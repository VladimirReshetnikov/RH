import IPRADerivations.Analysis.LinearAlgebra.DifferenceTensor.SpreadRamifiedUnit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadResidueProduct
import IPRADerivations.Core.SubstCommand

/-! A profile assigns a residue and a multiplicity to each of N
points. Replace each residue by its q centered integer coordinates.
Summing an inner product over the enlarged grid first contracts the
q coordinates pointwise. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueKernel

open_ipra
open LeanProofs.IPRA.Foundations.SignedSumScale (sum_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

structure Profile where
  mult : PTm 2
  phase : PTm 2

def range (P : Profile) (N q x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ lt (inst2 P.phase (var 0) (Syn.shift x)) (Syn.shift q))

ipra_subst range [Syn.subst_shift,Syn.shift_subst]

def value (P : Profile) (q w x : PTm n) :=
  ZT.ofNat (inst2 P.mult (quo w q) x) * test q (inst2 P.phase (quo w q) x) (rem w q)

def inner (P W : Profile) (q i x y : PTm n) :=
  ZT.ofNat (inst2 P.mult i x * inst2 W.mult i y) *
    test q (inst2 P.phase i x) (inst2 W.phase i y)

theorem subst_value {m : ℕ} (σ : Fin n → PTm m) (P : Profile) (q w x : PTm n) :
    (value P q w x).subst σ = value P (Syn.subst σ q) (Syn.subst σ w) (Syn.subst σ x) := by
  simp only [value,ZT.subst_mul,ZT.subst_ofNat,subst_test,subst_inst2,subst_ap2]

theorem subst_inner {m : ℕ} (σ : Fin n → PTm m) (P W : Profile) (q i x y : PTm n) :
    (inner P W q i x y).subst σ =
      inner P W (Syn.subst σ q) (Syn.subst σ i) (Syn.subst σ x) (Syn.subst σ y) := by
  simp only [inner,ZT.subst_mul,ZT.subst_ofNat,subst_test,subst_inst2,PTm.subst_mul]

def data (q x y : PTm n) := pairT q (pairT x y)

ipra_subst data

private def base (P W : Profile) : ZT 2 :=
  let z := var 1
  inner P W (fstT z) (var 0) (fstT (sndT z)) (sndT (sndT z))

def kernel (P W : Profile) : ZB := ⟨(base P W).pos,(base P W).neg⟩

theorem kernel_at (P W : Profile) (q i x y : PTm n) :
    ZT.toZ Γ ((kernel P W).val i (data q x y)) = ZT.toZ Γ (inner P W q i x y) := by
  change ZT.toZ Γ ((base P W).subst ![i,pairT q (pairT x y)]) = _
  simp only [base,subst_inner,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  apply ZT.toZ_eq
  ipra_rw [fst_pair q _,snd_pair q _,fst_pair x y,snd_pair x y] using [ZT.subst_eq,subst_inner]
  exact ZT.derive rfl

def represents (f : ZB) (P W : Profile) (N q x y z : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N*Syn.shift q) ⟶ ZT.eq (f.val (var 0) (Syn.shift z))
    (value P (Syn.shift q) (var 0) (Syn.shift x) * value W (Syn.shift q) (var 0) (Syn.shift y)))

ipra_subst represents [ZT.subst_eq,subst_value,Syn.subst_shift,Syn.shift_subst]

theorem entry (f : ZB) (P W : Profile) (N q x y z i j : PTm n)
    (h : Γ ⊢[PRAAx] represents f P W N q x y z)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j q) :
    Γ ⊢[PRAAx] ZT.eq ((offset f).val j (pairT (i*q) z))
      (ZT.ofNat (inst2 P.mult i x * inst2 W.mult i y) *
        (test q (inst2 P.phase i x) j * test q (inst2 W.phase i y) j)) := by
  have ht : Γ ⊢[PRAAx] lt (i*q+j) (N*q) := by
    refine le_trans ?_ (mul_le_mul_right q hi)
    refine le_congr ?_ ?_ (add_le_add_left (i*q) hj) <;> ipra_ring
  have e : Γ ⊢[PRAAx] ZT.eq (f.val (i*q+j) z) (value P q (i*q+j) x * value W q (i*q+j) y) := by
    ipra_elim h at (i*q+j) with [ht] using [represents,ZT.subst_eq,subst_value]
  have qr := BlockSum.qr_block (i := i) (Common.pos_of_one_le (le_trans (Common.one_le_succ _) hj)) hj
  apply ZT.derive
  rw [offset_at,ZT.toZ_eq e]
  have k (T : Profile) (w : PTm n) :
      ZT.toZ Γ (value T q (i*q+j) w) =
        ZT.toZ Γ (ZT.ofNat (inst2 T.mult i w) * test q (inst2 T.phase i w) j) := by
    apply ZT.toZ_eq
    unfold value
    ipra_rw [qr.andE₁,qr.andE₂] using [ZT.subst_eq,subst_test]
    exact ZT.derive rfl
  rw [ZT.toZ_mul,k P x,k W y]
  simp only [ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_mul,map_mul]
  ring

#print axioms entry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueKernel
