import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRealLeftPrefix

/-! A matching upper finite integral estimate. Between T and H the
signed modulus-one boundary can increase by at most one initial row
plus the cumulative integer rounding error. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRealLeftUpper

open_ipra
open LeanProofs.IPRA.Analysis
open PrincipalRealAxisHead (mass subst_mass)
open PrincipalRealLeftPrefix (step_mass)
variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The upper tangent bound for h↦h^(1−a/b) at an integer h≥1,
with the successor of the actual floor weight on the right. -/
theorem adjacent (K a b N : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hab : Γ ⊢[PRAAx] le a b)
    (hN : Γ ⊢[PRAAx] le one N) :
    let c := monus b a
    let w := succ (rootWeight K a b N)
    let v := rootWeight K a b (succ N)
    Γ ⊢[PRAAx] le (b*succ N*v) ((b*N+c)*w) := by
  intro c w v
  have hb := le_trans ha hab
  have ea := Common.pos_of_one_le ha
  have eb := eq_add_of_le hab
  have total : Γ ⊢[PRAAx] b ≐ succ (pred a+c) :=
    eb.eqTrans ((congrAdd ea (.eqRefl c)).eqTrans (succ_add (pred a) c))
  have bounds := le_trans (rw_spec_le K a b (succ N) hb) (PrincipalRealLeftWeight.next_bound K a b N hN)
  have factor := (congrAp2 powF eb (.eqRefl (succ N))).eqTrans (pw_add (succ N) a c)
  have weight := (congrAp2 powF eb (.eqRefl w)).eqTrans (pw_add w a c)
  have left : Γ ⊢[PRAAx] (pw v b*pw (succ N) a)*pw (succ N) c ≐ pw (succ N*v) b := by
    have e := natEq factor
    have f := natEq (pw_mul_bases (Γ := Γ) (succ N) v b)
    apply deriveNat
    ipra_simps
    rw [f,e]
    ring
  have right : Γ ⊢[PRAAx] (pw w b*pw N a)*pw (succ N) c ≐ pw (N*w) a*pw (succ N*w) c := by
    have e := natEq weight
    have f := natEq (pw_mul_bases (Γ := Γ) N w a)
    have g := natEq (pw_mul_bases (Γ := Γ) (succ N) w c)
    apply deriveNat
    ipra_simps
    rw [e,f,g]
    ring
  have powers := le_congr (left.eqTrans (congrAp2 powF total (.eqRefl _)))
    (right.eqTrans (congrMul (congrAp2 powF ea (.eqRefl _)) (.eqRefl _))) (mul_le_mul_right (pw (succ N) c) bounds)
  have result := WeightedAMGM.mult_convex powers
  have endEq : Γ ⊢[PRAAx] succ (pred a)*(N*w)+c*(succ N*w) ≐ (b*N+c)*w := by
    have e := natEq eb
    have f := natEq ea
    apply deriveNat
    ipra_simps
    rw [← f,e]
    ring
  exact le_congr ((congrMul total.eqSymm (.eqRefl _)).eqTrans (by ipra_ring)) endEq result

private def bound (K a b T H : PTm n) : Fm PTm n :=
  let c := monus b a
  let V := rootWeight K a b H
  let W := rootWeight K a b T
  le (b*H*V+c*mass one K a b T+c*V) (b*T*W+c*mass one K a b H+c*W+b*H*H)

ipra_subst bound [subst_le,PTm.subst_add,PTm.subst_mul,PTm.subst_monus,PTm.subst_succ,PTm.subst_zero,
  subst_rootWeight,subst_mass]

private theorem bound_at (K a b T H I : PTm n) (h : Γ ⊢[PRAAx] H ≐ I)
    (v : Γ ⊢[PRAAx] bound K a b T H) : Γ ⊢[PRAAx] bound K a b T I := by
  have m : Γ ⊢[PRAAx] mass one K a b H ≐ mass one K a b I := by
    ipra_congr (mass one (var 0) (var 1) (var 2) (var 3) : PTm 4) with [.eqRefl K,.eqRefl a,.eqRefl b,h] using [subst_mass]
  have r : Γ ⊢[PRAAx] rootWeight K a b H ≐ rootWeight K a b I := by
    ipra_congr (rootWeight (var 0) (var 1) (var 2) (var 3) : PTm 4) with [.eqRefl K,.eqRefl a,.eqRefl b,h] using [subst_rootWeight]
  exact le_congr (congrAdd (congrAdd (congrMul (congrMul (.eqRefl _) h) r) (.eqRefl _)) (congrMul (.eqRefl _) r))
    (congrAdd (congrAdd (congrAdd (.eqRefl _) (congrMul (.eqRefl _) m)) (.eqRefl _)) (congrMul (congrMul (.eqRefl _) h) h)) v

private theorem step (K a b T H : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hab : Γ ⊢[PRAAx] le a b)
    (hH : Γ ⊢[PRAAx] le one H) (prev : Γ ⊢[PRAAx] bound K a b T H) : Γ ⊢[PRAAx] bound K a b T (succ H) := by
  have next := adjacent K a b H ha hab hH
  have m := natEq (step_mass (Γ := Γ) K a b H)
  have e := natEq (eq_add_of_le hab)
  unfold bound at prev ⊢
  ipra_le sl prev+sl next+sl (zero_le (b*H))+sl (zero_le a) using
    try ipra_simps
    rw [m,e]
    ring

/-- The change in signed corrected numerator is bounded above by the
loss of one endpoint weight and at most b H² rounding units. -/
theorem boundary_from (K a b T H : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hab : Γ ⊢[PRAAx] le a b)
    (hT : Γ ⊢[PRAAx] le one T) (range : Γ ⊢[PRAAx] le T H) :
    let c := monus b a
    let V := rootWeight K a b H
    let W := rootWeight K a b T
    Γ ⊢[PRAAx] le (b*H*V+c*mass one K a b T+c*V) (b*T*W+c*mass one K a b H+c*W+b*H*H) := by
  let sh (t : PTm n) := Syn.shift t
  have all : Γ ⊢[PRAAx] .all (bound (sh K) (sh a) (sh b) (sh T) (sh T+var 0)) := by
    ipra_qfind (by simp [bound,le,Fm.QF]) [sh,subst_bound,PTm.subst_add]
    · exact bound_at K a b T T _ (add_zero T).eqSymm (le_add_right _ _)
    · exact bound_at _ _ _ _ _ _ (add_succ _ _).eqSymm (step (sh K) (sh a) (sh b) (sh T) _
        (Order.shift_one_le ha).wk (Order.shift_le hab).wk (le_trans (Order.shift_one_le hT).wk (le_add_right _ _)) Prf.hyp0)
  have h : Γ ⊢[PRAAx] bound K a b T (T+monus H T) := by
    ipra_simpa_inst [sh,subst_bound,PTm.subst_add] using all.allE (monus H T)
  exact bound_at _ _ _ _ _ _ (eq_add_of_le range).eqSymm h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRealLeftUpper
