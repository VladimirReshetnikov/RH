import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadResidueContraction

/-! A marker is supported on one point. Its scalar product with a
wave is the centered residue test at that point. Two markers give
the equality test scaled by q(q−1). -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueKernel

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def marker : Profile := ⟨spike,zero⟩

def wave (D : PTm 2) : Profile := ⟨one,D⟩

theorem select (f g : ZB) (N x y a : PTm n) (ha : Γ ⊢[PRAAx] lt a N)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      ZT.eq (f.val (var 0) (Syn.shift x))
        (ZT.ofNat (eqb (Syn.shift a) (var 0))*g.val (var 0) (Syn.shift y)))) :
    ZT.toZ Γ (f.sum N x) = ZT.toZ Γ (g.val a y) := by
  let b : ZB := ⟨dB g.pos,dB g.neg⟩
  refine (ZB.toZ_sum_congr f b x (pairT a y) N ?_).trans ?_
  · ipra_enter [hi]
    apply ZT.derive
    refine (ZT.toZ_eq (h.allOpen.wk.impE hi)).trans ?_
    rw [ZT.toZ_mul,ZT.toZ_ofNat,ZB.toZ_val,ZB.toZ_val]
    simp only [b,inst2_dB,Syn.shift,Q.mk_mul,map_mul,
      natEq (Common.congrEqb (fst_pair _ _) (.eqRefl _)),
      natEq (congrInst2 _ (.eqRefl _) (snd_pair _ _))]
    ring
  · rw [ZB.toZ_sum,ZB.toZ_val]
    exact congrArg₂ (· - ·) (natEq (sum_delta g.pos ha)) (natEq (sum_delta g.neg ha))

theorem marker_at (W : Profile) (N q x y : PTm n) (hx : Γ ⊢[PRAAx] lt x N) :
    ZT.toZ Γ ((kernel marker W).sum N (data q x y)) =
      Groth.ι (Q.mk Γ (inst2 W.mult x y))*ZT.toZ Γ (test q zero (inst2 W.phase x y)) := by
  refine (select _ (kernel (wave zero) W) _ _ (data q x y) _ hx ?_).trans ?_
  · ipra_enter [_hi] using [subst_data]
    apply ZT.derive
    rw [kernel_at,ZT.toZ_mul,kernel_at]
    simp only [inner,ZT.toZ_mul,ZT.toZ_ofNat,marker,wave,spike_at,Q.mk_mul,map_mul,
      show ∀ i t : PTm (n+1), inst2 (one : PTm 2) i t = one by simp [inst2],Q.mk_one,map_one]
    ring
  · rw [kernel_at]
    simp only [inner,ZT.toZ_mul,ZT.toZ_ofNat,wave,Q.mk_mul,map_mul,
      show inst2 (one : PTm 2) x x = one by simp [inst2],
      show inst2 (zero : PTm 2) x x = zero by simp [inst2],Q.mk_one,map_one]
    rw [_root_.one_mul]

theorem marker_range (N q x : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] range marker N q x := by
  unfold range
  ipra_enter [_hi] with [hq]
  simpa only [marker,inst2,PTm.subst_zero] using (show _ ⊢[PRAAx] lt zero _ from hq)

theorem mixed (D : PTm 2) (f : ZB) (N q x y z : PTm n) (hx : Γ ⊢[PRAAx] lt x N)
    (hq : Γ ⊢[PRAAx] le one q) (hy : Γ ⊢[PRAAx] range (wave D) N q y)
    (h : Γ ⊢[PRAAx] represents f marker (wave D) N q x y z) :
    ZT.toZ Γ (f.sum (N*q) z) = Groth.ι (Q.mk Γ q)*ZT.toZ Γ (test q zero (inst2 D x y)) := by
  rw [contract _ _ _ _ _ _ _ _ h (marker_range _ _ _ hq) hy,marker_at _ _ _ _ _ hx]
  simp only [wave,show inst2 (one : PTm 2) x y = one by simp [inst2],Q.mk_one,map_one,_root_.one_mul]

theorem diagonal (f : ZB) (N q x y z : PTm n) (hx : Γ ⊢[PRAAx] lt x N)
    (hq : Γ ⊢[PRAAx] le one q) (h : Γ ⊢[PRAAx] represents f marker marker N q x y z) :
    ZT.toZ Γ (f.sum (N*q) z) =
      Groth.ι (Q.mk Γ q)*(Groth.ι (Q.mk Γ q)-1)*Groth.ι (Q.mk Γ (eqb y x)) := by
  rw [contract _ _ _ _ _ _ _ _ h (marker_range _ _ _ hq) (marker_range _ _ _ hq),marker_at _ _ _ _ _ hx]
  simp only [marker,spike_at,show inst2 (zero : PTm 2) x y = zero by simp [inst2],
    test,ZT.toZ,natEq (eqb_of_eq (.eqRefl zero)),Q.mk_mul,map_mul,Q.mk_one,map_one]
  ring

#print axioms mixed
#print axioms diagonal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueKernel
