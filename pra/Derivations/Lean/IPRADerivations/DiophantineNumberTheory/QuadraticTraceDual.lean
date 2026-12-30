import IPRADerivations.DiophantineNumberTheory.QuadraticTracePairing

/-! # Transporting dual vectors along a quadratic split

If a = (r−1)b + Pu and Rb = Pv, the quotient of Ra by P is
(r−1)v + Ru. This identity uses only linearity of the rows of R. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.ZB

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_up_signed {m : ℕ} (σ : Fin n → PTm m) (c : ZT n) :
    (c.subst fun i => var i.succ).subst (Syn.up σ) =
      (c.subst σ).subst (fun i => var i.succ) :=
  congrArg₂ ZT.mk (Syn.subst_up_shift σ c.pos) (Syn.subst_up_shift σ c.neg)

ipra_subst combination [subst_up_signed,subst_val,ZT.subst_eq,ZT.subst_add,ZT.subst_mul]

/-- A signed matrix acts linearly on the vectors in its column range. -/
theorem action_combination (R a b c : ZB) (N p x y z : PTm n) (B C : ZT n)
    (h : Γ ⊢[PRAAx] combination a b c N x y z B C) :
    Γ ⊢[PRAAx] combination (action R a) (action R b) (action R c) N
      (actionArgs N p x) (actionArgs N p y) (actionArgs N p z) B C := by
  unfold combination
  ipra_enter [hi] with [h] using [subst_combination,subst_actionArgs]
  have row := dot_combination a b c R _ _ _ _ (pairT (var 0) (Syn.shift p)) _ _ h
  apply ZT.derive
  simp only [ZT.toZ_add,ZT.toZ_mul]
  rw [ZT.toZ_eq (action_at R a _ _ _ _),ZT.toZ_eq (action_at R b _ _ _ _),
    ZT.toZ_eq (action_at R c _ _ _ _)]
  simpa only [ZT.toZ_add,ZT.toZ_mul,Syn.shift] using ZT.toZ_eq row

#print axioms subst_combination
#print axioms action_combination

end LeanProofs.IPRA.ZB

namespace LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem dual_row {A B U V Z T D : ZT n}
    (hm : Γ ⊢[PRAAx] ZT.eq A (T*B+D*U))
    (hb : Γ ⊢[PRAAx] ZT.eq B (D*V))
    (hz : Γ ⊢[PRAAx] ZT.eq Z (T*V+ZT.ofNat one*U)) :
    Γ ⊢[PRAAx] ZT.eq A (D*Z) := by
  ipra_zlc hm + ZT.toZ Γ T * hb - ZT.toZ Γ D * hz

theorem dual_of_split (R a b u v z : ZB) (N p P r x : PTm n)
    (ha : Γ ⊢[PRAAx] split a b u N P r x)
    (hb : Γ ⊢[PRAAx] dual R b v N p P x)
    (hz : Γ ⊢[PRAAx] ZB.combination z v (ZB.action R u) N x x (ZB.actionArgs N p x)
      (ZT.ofNat r - ZT.ofNat one) (ZT.ofNat one)) :
    Γ ⊢[PRAAx] dual R a z N p P x := by
  have hm := ZB.action_combination R a b u N p x x x _ _ ha
  refine .allImpI ?_
  refine dual_row hm.allImpOpen hb.allImpOpen ?_
  simpa only [ZT.subst_ofNat,one,PTm.subst_succ,PTm.subst_zero] using hz.allImpOpen

#print axioms dual_of_split

end LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing
