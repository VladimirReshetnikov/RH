import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRealLeftWeight
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRealAxisHead

/-! A one-sided finite integral estimate for the actual dyadic
Dirichlet weights of the modulus-one principal series. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRealLeftPrefix

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (gcd_comm_one)
open PrincipalRealAxisHead (mass mass_zero mass_succ subst_mass)
open GaussianCoefficientNameBounds (unit subst_unit)
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem step_mass (K a b H : PTm n) :
    Γ ⊢[PRAAx] mass one K a b (succ H) ≐ mass one K a b H+rootWeight K a b (succ H) := by
  have bit := eqb_of_eq (gcd_comm_one (Common.succ_pos H) (PowerResidue.gcd_one_left (Γ := Γ) (succ H)))
  exact (mass_succ one K a b H).eqTrans (congrAdd (.eqRefl _) ((congrMul bit (.eqRefl _)).eqTrans (one_mul _)))

private def invariant (K a b H : PTm n) : Fm PTm n :=
  le (monus b a*mass one K a b H + a*unit K) (b*H*rootWeight K a b H+b*H*H)

ipra_subst invariant [subst_le,PTm.subst_monus,PTm.subst_mul,PTm.subst_add,PTm.subst_succ,PTm.subst_zero,
  subst_mass,subst_rootWeight,subst_unit]

private theorem first (K a b : PTm n) (hab : Γ ⊢[PRAAx] le a b) : Γ ⊢[PRAAx] invariant K a b one := by
  have massOne := (step_mass (Γ := Γ) K a b zero).eqTrans ((congrAdd (mass_zero one K a b) (rw_one K a b)).eqTrans (zero_add _))
  have e := natEq (eq_add_of_le hab)
  have m := natEq massOne
  have w := natEq (rw_one (Γ := Γ) K a b)
  unfold invariant
  ipra_le sl (zero_le b) using
    try ipra_simps
    dsimp only [unit]
    rw [m,w,e]
    ring

private theorem step (K a b H : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hab : Γ ⊢[PRAAx] le a b)
    (ih : Γ ⊢[PRAAx] invariant K a b H) : Γ ⊢[PRAAx] invariant K a b (succ H) := by
  let c := monus b a
  let M := mass one K a b H
  let w := rootWeight K a b H
  let v := rootWeight K a b (succ H)
  have adjacent := PrincipalRealLeftWeight.adjacent K a b H ha hab
  have e := natEq (eq_add_of_le hab)
  have m := natEq (step_mass (Γ := Γ) K a b H)
  change Γ ⊢[PRAAx] le (c*M+a*unit K) (b*H*w+b*H*H) at ih
  change Γ ⊢[PRAAx] le (b*H*w) ((b*H+a)*succ v) at adjacent
  unfold invariant
  ipra_le sl ih + sl adjacent + sl (zero_le (b*H)) + sl (zero_le c) using
    try dsimp only [c,M,w,v] at *
    try ipra_simps
    rw [m,e]
    ring

/-- The first-order integral lower estimate loses at most b H² dyadic
rounding units over the complete finite prefix. -/
theorem boundary_mass (K a b H : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hab : Γ ⊢[PRAAx] le a b)
    (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] le (monus b a*mass one K a b H+a*unit K) (b*H*rootWeight K a b H+b*H*H) := by
  let sh (t : PTm n) := Syn.shift t
  have all : Γ ⊢[PRAAx] .all (invariant (sh K) (sh a) (sh b) (succ (var 0))) := by
    ipra_qfind (by simp [invariant,le,Fm.QF]) [sh,subst_invariant]
    · exact first _ _ _ hab
    · exact step _ _ _ _ (Order.shift_one_le ha).wk (Order.shift_le hab).wk Prf.hyp0
  have ep := Common.pos_of_one_le hH
  have h : Γ ⊢[PRAAx] invariant K a b (succ (pred H)) := by
    ipra_simpa_inst [sh,subst_invariant,PTm.subst_succ] using all.allE (pred H)
  have massEq : Γ ⊢[PRAAx] mass one K a b (succ (pred H)) ≐ mass one K a b H := by
    ipra_congr (mass one (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl K,.eqRefl a,.eqRefl b,ep.eqSymm] using [subst_mass]
  have rootEq : Γ ⊢[PRAAx] rootWeight K a b (succ (pred H)) ≐ rootWeight K a b H := by
    ipra_congr (rootWeight (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl K,.eqRefl a,.eqRefl b,ep.eqSymm] using [subst_rootWeight]
  exact le_congr (congrAdd (congrMul (.eqRefl _) massEq) (.eqRefl _))
    (congrAdd (congrMul (congrMul (.eqRefl b) ep.eqSymm) rootEq)
      (congrMul (congrMul (.eqRefl b) ep.eqSymm) ep.eqSymm)) h

private def transport (K a b T H : PTm n) : Fm PTm n :=
  let c := monus b a
  le (b*T*rootWeight K a b T+c*mass one K a b H)
     (b*H*rootWeight K a b H+c*mass one K a b T+b*H*H)

ipra_subst transport [subst_le,PTm.subst_add,PTm.subst_mul,PTm.subst_monus,
  PTm.subst_succ,PTm.subst_zero,subst_rootWeight,subst_mass]

private theorem advance (K a b T H : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hab : Γ ⊢[PRAAx] le a b)
    (prev : Γ ⊢[PRAAx] transport K a b T H) : Γ ⊢[PRAAx] transport K a b T (succ H) := by
  have adj := PrincipalRealLeftWeight.adjacent (Γ := Γ) K a b H ha hab
  have m := natEq (step_mass (Γ := Γ) K a b H)
  have e := natEq (eq_add_of_le hab)
  unfold transport at prev ⊢
  ipra_le sl prev+sl adj+sl (zero_le (b*H))+sl (zero_le (monus b a)) using
    try ipra_simps
    rw [m,e]
    ring

private theorem transport_at (K a b T H I : PTm n) (h : Γ ⊢[PRAAx] H ≐ I)
    (prev : Γ ⊢[PRAAx] transport K a b T H) : Γ ⊢[PRAAx] transport K a b T I := by
  have massEq : Γ ⊢[PRAAx] mass one K a b H ≐ mass one K a b I := by
    ipra_congr (mass one (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl K,.eqRefl a,.eqRefl b,h] using [subst_mass]
  have rootEq : Γ ⊢[PRAAx] rootWeight K a b H ≐ rootWeight K a b I := by
    ipra_congr (rootWeight (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl K,.eqRefl a,.eqRefl b,h] using [subst_rootWeight]
  exact le_congr (congrAdd (.eqRefl _) (congrMul (.eqRefl _) massEq))
    (congrAdd (congrAdd (congrMul (congrMul (.eqRefl _) h) rootEq) (.eqRefl _))
      (congrMul (congrMul (.eqRefl _) h) h)) prev

/-- Between any earlier and later cutoff, the signed regularized real
prefix for the trivial modulus can decrease by at most b H² rounding
units. Both cutoffs use the same dyadic weights. -/
theorem boundary_from (K a b T H : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hab : Γ ⊢[PRAAx] le a b)
    (range : Γ ⊢[PRAAx] le T H) : Γ ⊢[PRAAx]
    le (b*T*rootWeight K a b T+monus b a*mass one K a b H)
      (b*H*rootWeight K a b H+monus b a*mass one K a b T+b*H*H) := by
  let sh (x : PTm n) := Syn.shift x
  have all : Γ ⊢[PRAAx] .all (transport (sh K) (sh a) (sh b) (sh T) (sh T+var 0)) := by
    ipra_qfind (by simp [transport,le,Fm.QF]) [sh,subst_transport,PTm.subst_add]
    · exact transport_at K a b T T _ (add_zero T).eqSymm (le_add_right _ _)
    · exact transport_at _ _ _ _ _ _ (add_succ _ _).eqSymm
        (advance (sh K) (sh a) (sh b) (sh T) (sh T+var 0)
          (Order.shift_one_le ha).wk (Order.shift_le hab).wk Prf.hyp0)
  have h : Γ ⊢[PRAAx] transport K a b T (T+monus H T) := by
    ipra_simpa_inst [sh,subst_transport,PTm.subst_add] using all.allE (monus H T)
  exact transport_at _ _ _ _ _ _ (eq_add_of_le range).eqSymm h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRealLeftPrefix
