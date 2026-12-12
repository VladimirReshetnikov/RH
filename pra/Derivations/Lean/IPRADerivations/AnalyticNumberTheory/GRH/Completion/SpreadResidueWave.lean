import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadResidueMarker

/-! For distinct linear forms over a finite field exactly one
q-th of the vectors give equal readings. This balancing identity
makes their expanded integer waves orthogonal. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueKernel

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coincidence (D : PTm 2) : PTm 2 :=
  eqb (inst2 D (var 0) (fstT (var 1))) (inst2 D (var 0) (sndT (var 1)))

def count (D : PTm 2) (N x y : PTm n) :=
  ap2 (sumF (coincidence D)) N (pairT x y)

def balance (D : PTm 2) (N q x y : PTm n) :=
  (q*count D N x y + N*eqb y x ≐ N + q*N*eqb y x)

ipra_subst count
ipra_subst balance

theorem coincidence_at (D : PTm 2) (i x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (coincidence D) i (pairT x y) ≐ eqb (inst2 D i x) (inst2 D i y) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT x y] (coincidence D) ≐ _
  simp only [coincidence,subst_eqb,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair x y,snd_pair x y]

theorem diagonal_balance (D : PTm 2) (N q x : PTm n) :
    Γ ⊢[PRAAx] balance D N q x x := by
  have e : Γ ⊢[PRAAx] count D N x x ≐ N := by
    refine Prf.eqTrans ?_ (sum_one_body _ zero)
    unfold count
    apply sum_congr_bounded
    ipra_enter [_hi]
    rw [show ∀ (i y : PTm (n+1)), inst2 (one : PTm 2) i y = one by simp [inst2]]
    exact (coincidence_at _ _ _ _).eqTrans (eqb_of_eq (.eqRefl _))
  unfold balance
  ipra_rw [e,eqb_of_eq (.eqRefl x)]
  ipra_ring

private theorem term (D : PTm 2) (q x y i : PTm n) :
    let f := kernel (wave D) (wave D)
    let z := data q x y
    Γ ⊢[PRAAx] inst2 f.pos i z + one ≐ inst2 f.neg i z + q*eqb (inst2 D i x) (inst2 D i y) := by
  intro f z
  apply deriveNat
  have e := kernel_at (Γ := Γ) (wave D) (wave D) q i x y
  rw [ZB.toZ_val,inner,ZT.toZ_mul,ZT.toZ_ofNat] at e
  simp only [wave,show ∀ u t : PTm n, inst2 (one : PTm 2) u t = one by simp [inst2],
    test,ZT.toZ,Q.mk_mul,Q.mk_one,map_mul,map_one] at e
  simp only [f,z,wave,Q.mk_add,map_add,Q.mk_mul,map_mul,Q.mk_one,map_one]
  linear_combination e

theorem centered (D : PTm 2) (N q x y : PTm n) :
    let f := kernel (wave D) (wave D)
    let z := data q x y
    Γ ⊢[PRAAx] ap2 (sumF f.pos) N z + N ≐ ap2 (sumF f.neg) N z + q*count D N x y := by
  intro f z
  unfold count
  ipra_sum_lin on N [hi] using [z,subst_data]
  ipra_rw [coincidence_at D (var 0) (Syn.shift x) (Syn.shift y)]
  exact term D _ _ _ _

theorem orthogonal (D : PTm 2) (f : ZB) (N q x y z : PTm n)
    (hx : Γ ⊢[PRAAx] range (wave D) N q x) (hy : Γ ⊢[PRAAx] range (wave D) N q y)
    (e : Γ ⊢[PRAAx] balance D N q x y)
    (h : Γ ⊢[PRAAx] represents f (wave D) (wave D) N q x y z) :
    ZT.toZ Γ (f.sum (N*q) z) =
      Groth.ι (Q.mk Γ q)*(Groth.ι (Q.mk Γ q)-1)*Groth.ι (Q.mk Γ N)*Groth.ι (Q.mk Γ (eqb y x)) := by
  rw [contract _ _ _ _ _ _ _ _ h hx hy,ZB.toZ_sum]
  have a := natEq (centered (Γ := Γ) D N q x y)
  have b := natEq e
  simp only [Q.mk_add,map_add,Q.mk_mul,map_mul] at a b
  linear_combination Groth.ι (Q.mk Γ q)*a + Groth.ι (Q.mk Γ q)*b

#print axioms diagonal_balance
#print axioms orthogonal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueKernel
