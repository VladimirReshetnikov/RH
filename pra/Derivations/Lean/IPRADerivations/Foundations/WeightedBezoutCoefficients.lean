import IPRADerivations.Core.MultiSums
import IPRADerivations.DiophantineNumberTheory.GcdList
import IPRADerivations.Foundations.SignedBezout
import IPRADerivations.Foundations.SignedSumLemmas

/-! # Signed coefficients for the prefix gcd

Compute the coefficient of a fixed position by primitive recursion on
the prefix length. At the new position take the right Bézout coefficient.
At earlier positions multiply the old coefficient by the left one.
The construction includes zero weights and zero prefix gcds. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 14500

namespace LeanProofs.IPRA.Foundations.WeightedBezout

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.GcdList (gv)
open SignedBezout (u v subst_u subst_v)

variable {n m : ℕ} {Γ : List (Fm PTm n)} (w : PTm 2)

private def encode (a : ZT n) := pairT a.pos a.neg
private def decode (c : PTm n) : ZT n := ⟨fstT c,sndT c⟩

private theorem subst_encode (σ : Fin n → PTm m) (a : ZT n) :
    Syn.subst σ (encode a) = encode (a.subst σ) := by
  simp only [encode,subst_pairT,ZT.subst]

private theorem subst_decode (σ : Fin n → PTm m) (c : PTm n) :
    (decode c).subst σ = decode (Syn.subst σ c) := by
  simp only [decode,ZT.subst,subst_fstT,subst_sndT]

private def update (N c i x : PTm n) : ZT n :=
  let a := gv w N x
  let b := ZT.ofNat (inst2 w N x)
  let t := u a b * decode c
  t + ZT.ofNat (eqb i N) * (v a b - t)

private theorem subst_update (σ : Fin n → PTm m) (N c i x : PTm n) :
    (update w N c i x).subst σ =
      update w (Syn.subst σ N) (Syn.subst σ c) (Syn.subst σ i) (Syn.subst σ x) := by
  simp only [update,gv,ZT.subst_add,ZT.subst_mul,ZT.subst_sub,ZT.subst_ofNat,subst_eqb,
    subst_ap2,subst_u,subst_v,subst_decode,subst_inst2]

private def step : PTm 4 := encode (update w (var 0) (var 1) (var 2) (var 3))

private def code (N i x : PTm n) :=
  ap3 (recDef (zero : PTm 2) (step w)) N i x

def coefficient (N i x : PTm n) := decode (code w N i x)

theorem subst_coefficient (σ : Fin n → PTm m) (N i x : PTm n) :
    (coefficient w N i x).subst σ =
      coefficient w (Syn.subst σ N) (Syn.subst σ i) (Syn.subst σ x) := by
  simp only [coefficient,code,subst_decode,subst_ap3]

private theorem next (N i x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (coefficient w (succ N) i x) (update w N (code w N i x) i x) := by
  have h : Γ ⊢[PRAAx] code w (succ N) i x ≐ encode (update w N (code w N i x) i x) := by
    refine (rec_succ_vecCons (zero : PTm 2) (step w) N ![i,x]).eqTrans ?_
    change Γ ⊢[PRAAx] Syn.subst ![N,code w N i x,i,x] (step w) ≐ _
    simp only [step,subst_encode,subst_update,Syn.subst_var,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three]
    exact .eqRefl _
  exact ZT.eq_of_parts h.fstE h.sndE

theorem coefficient_old {N i : PTm n} (x : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] ZT.eq (coefficient w (succ N) i x)
      (u (gv w N x) (ZT.ofNat (inst2 w N x)) * coefficient w N i x) := by
  apply ZT.derive
  rw [ZT.toZ_eq (next w N i x)]
  simp only [update,coefficient,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_ofNat,
    Q.sound (eqb_of_ne (Common.ne_of_lt hi)),Q.mk_zero,map_zero]
  ring

theorem coefficient_new (N x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (coefficient w (succ N) N x) (v (gv w N x) (ZT.ofNat (inst2 w N x))) := by
  apply ZT.derive
  rw [ZT.toZ_eq (next w N N x)]
  simp only [update,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_ofNat,
    Q.sound (eqb_of_eq (Γ := Γ) (.eqRefl N)),Q.mk_one,map_one,_root_.one_mul,ZT.toZ_sub]
  ring

#print axioms coefficient_old
#print axioms coefficient_new

end LeanProofs.IPRA.Foundations.WeightedBezout
