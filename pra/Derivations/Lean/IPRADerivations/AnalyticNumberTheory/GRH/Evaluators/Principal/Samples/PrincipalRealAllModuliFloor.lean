import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRealRepeatedPrimeTransfer
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRealSieveUniformBudget
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.FactorVector

/-! The corrected real principal numerator has a strictly signed
finite margin at every positive modulus. The proof uses bounded
quantifier-free induction on an integer sum of violations. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRealAllModuliFloor

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (pack subst_pack projections projections_pack)
open LeanProofs.IPRA.Foundations.BoundedFormulas (at1 at1_subst)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct (phi_one)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime lpf)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (lpf_prime' lpf_dvd')
open LeanProofs.IPRA.AnalyticNumberTheory.CoprimeModulus (two_le_of_ne)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd' gcd_comm_one)
open LeanProofs.IPRA.Algebra.CubeRootTwo (sg sg_zero sg_succ)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open PrincipalRealAxisHead (mass subst_mass)
open PrincipalRealSieveTransfer (boundary weightedMass)
variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

private def lhs (m K a b H : PTm n) : PTm n := b*unit K+num 4*m*m*weightedMass m K a b H
private def rhs (m K a b H : PTm n) : PTm n := num 4*m*m*boundary m K a b H
private def floorAt (m K a b H : PTm n) : Fm PTm n := le (lhs m K a b H) (rhs m K a b H)
private def bad (m K a b t : PTm n) : PTm n :=
  sg m*monus (lhs m K a b (m*t)) (rhs m K a b (m*t))

ipra_subst lhs [weightedMass,subst_unit,subst_mass,PTm.subst_add,PTm.subst_mul,PTm.subst_monus,
  PTm.subst_zero,PTm.subst_succ,num]
ipra_subst rhs [boundary,phi,subst_ap2,subst_rootWeight,PTm.subst_mul,PTm.subst_zero,PTm.subst_succ,num]
ipra_subst floorAt [subst_le,subst_lhs,subst_rhs]
ipra_subst bad [sg,Signum.sg,subst_lhs,subst_rhs,PTm.subst_monus,PTm.subst_mul,PTm.subst_zero,PTm.subst_succ]

private def field (k : Fin 4) (x : PTm n) : PTm n := at1 (projections 4 k) x
private theorem subst_field {r : ℕ} (k : Fin 4) (σ : Fin n → PTm r) (x : PTm n) :
    Syn.subst σ (field k x) = field k (Syn.subst σ x) := at1_subst _ _ _
private def body : PTm 2 := bad (var 0) (field 0 (var 1)) (field 1 (var 1)) (field 2 (var 1)) (field 3 (var 1))
private def data (K a b t : PTm n) : PTm n := pack ![K,a,b,t]
ipra_subst data [subst_pack]

private theorem entry (m K a b t : PTm n) : Γ ⊢[PRAAx] inst2 body m (data K a b t) ≐ bad m K a b t := by
  let xs : Fin 4 → PTm n := ![K,a,b,t]
  let x := data K a b t
  have get (k : Fin 4) : Γ ⊢[PRAAx] field k x ≐ xs k := projections_pack xs k
  have e : Γ ⊢[PRAAx] bad m (field 0 x) (field 1 x) (field 2 x) (field 3 x) ≐
      bad m (xs 0) (xs 1) (xs 2) (xs 3) := by
    ipra_congr (bad (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl m,get 0,get 1,get 2,get 3] using [subst_bad]
  simp [xs] at e
  simpa only [x,xs,body,inst2,subst_bad,subst_field,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_succ] using e

private theorem positive_bad (m K a b t : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] bad m K a b t ≐ monus (lhs m K a b (m*t)) (rhs m K a b (m*t)) :=
  (congrMul ((Common.congrSg (Common.pos_of_one_le hm)).eqTrans (sg_succ _)) (.eqRefl _)).eqTrans (one_mul _)

private theorem move (m q K a b H I : PTm n) (eq : Γ ⊢[PRAAx] m ≐ q) (ei : Γ ⊢[PRAAx] H ≐ I)
    (h : Γ ⊢[PRAAx] floorAt m K a b H) : Γ ⊢[PRAAx] floorAt q K a b I := by
  have l : Γ ⊢[PRAAx] lhs m K a b H ≐ lhs q K a b I := by
    ipra_congr (lhs (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [eq,.eqRefl K,.eqRefl a,.eqRefl b,ei] using [subst_lhs]
  have r : Γ ⊢[PRAAx] rhs m K a b H ≐ rhs q K a b I := by
    ipra_congr (rhs (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [eq,.eqRefl K,.eqRefl a,.eqRefl b,ei] using [subst_rhs]
  exact le_congr l r h

private def admissible (Q K a b t : PTm n) : Fm PTm n :=
  le one Q ⋏ le one a ⋏ le a b ⋏ le b (two*a) ⋏ le one t ⋏
    le (num 512*pw Q (num 3)*((Q*t)*(Q*t))) (unit K) ⋏
    le (num 128*pw Q (num 4)*rootWeight K a b t) (unit K)

ipra_subst admissible [Fm.subst_and,subst_le,PTm.subst_mul,subst_rootWeight,subst_unit,pw,subst_ap2,
  LeanProofs.IPRA.PTm.subst_num,two,one,PTm.subst_succ,PTm.subst_zero]

private theorem initial (Q K a b t : PTm n) (h : Γ ⊢[PRAAx] admissible Q K a b t) :
    Γ ⊢[PRAAx] floorAt one K a b t := by
  have hQ := h.andE₁
  have ha := h.andE₂.andE₁
  have ab := h.andE₂.andE₂.andE₁
  have half := h.andE₂.andE₂.andE₂.andE₁
  have later := h.andE₂.andE₂.andE₂.andE₂
  have ht := later.andE₁
  have clock := later.andE₂.andE₁
  have tQ : Γ ⊢[PRAAx] le t (Q*t) := le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right t hQ)
  have cQ : Γ ⊢[PRAAx] le (num 4) (num 512*pw Q (num 3)) := le_trans (le_of_eq_add (d := num 508) (by ipra_ring))
    (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (num 512) (pw_one_le hQ _)))
  have pay := le_trans (Common.mul_le_mul cQ (Common.mul_le_mul tQ tQ)) clock
  have home := PrincipalRealLeftPrefix.boundary_mass K a b t ha ab ht
  have ph := natEq (phi_one (Γ := Γ) (n := n))
  unfold floorAt lhs rhs boundary weightedMass
  ipra_le 4*sl home+2*𝔞 (unit K)*sl half+𝔞 b*sl pay using
    try ipra_simps
    rw [ph]
    ring

private theorem factor_case (Q K a b t u : PTm n) (h : Γ ⊢[PRAAx] admissible Q K a b t)
    (large : Γ ⊢[PRAAx] le two u) (lim : Γ ⊢[PRAAx] le u Q)
    (prior : Γ ⊢[PRAAx] ap2 (sumF body) u (data K a b t) ≐ zero) :
    Γ ⊢[PRAAx] floorAt u K a b (u*t) := by
  let d := lpf u
  let m := quo u d
  have hp := lpf_prime' large
  have hd := le_trans Common.one_le_two hp.andE₁
  have form : Γ ⊢[PRAAx] u ≐ d*m := eq_of_dvd' (Common.pos_of_one_le hd) (lpf_dvd' large)
  have hm : Γ ⊢[PRAAx] le one m := by
    refine (zero_or_succ m).orE ?_ (Common.one_le_of_pos Prf.hyp0)
    have zeroU := form.wk.eqTrans ((congrMul (.eqRefl _) (Prf.hyp0 : (m ≐ zero)::Γ ⊢[PRAAx] m ≐ zero)).eqTrans (mul_zero _))
    exact not_succ_le_self zero _ (le_congr (.eqRefl _) zeroU (le_trans Common.one_le_two large.wk))
  have less : Γ ⊢[PRAAx] lt m u := by
    change Γ ⊢[PRAAx] le (succ m) u
    have e := natEq form
    have hpd : Γ ⊢[PRAAx] le two d := hp.andE₁
    ipra_le sl hm+𝔞 m*sl hpd using rw [e]; ring
  have base := (positive_bad m K a b t hm).eqSymm.eqTrans
    ((entry m K a b t).eqSymm.eqTrans (sum_zero_elim body prior less))
  have state : Γ ⊢[PRAAx] floorAt m K a b (m*t) := base
  have fit := le_congr (form.eqTrans (mul_comm _ _)) (.eqRefl _) lim
  have ha := h.andE₂.andE₁
  have ab := h.andE₂.andE₂.andE₁
  have half := h.andE₂.andE₂.andE₂.andE₁
  have later := h.andE₂.andE₂.andE₂.andE₂
  have ht := later.andE₁
  have pay := PrincipalRealSieveUniformBudget.factor Q K a b m d t hm hd ht fit later.andE₂.andE₁ later.andE₂.andE₂
  have target : Γ ⊢[PRAAx] floorAt (m*d) K a b (d*(m*t)) := by
    refine (eq_or_ne (rem m d) zero).orE ?_ ?_
    · exact .impE (.impE (PrincipalRealRepeatedPrimeTransfer.floor_step m K a b d t ha.wk ab.wk hm.wk hp.wk Prf.hyp0 ht.wk) pay.wk) state.wk
    · have cp := ChangedLevelPrimePrefix.coprime_right hp.wk (Common.pos_of_one_le hm.wk) Prf.hyp0
      have fresh := gcd_comm_one (Common.pos_of_one_le hd.wk) cp
      exact .impE (.impE (PrincipalRealFreshPrimeTransfer.floor_step m K a b d t ha.wk ab.wk half.wk hm.wk hp.wk fresh ht.wk) pay.wk) state.wk
  exact move _ _ _ _ _ _ _ ((mul_comm _ _).eqTrans form.eqSymm)
    ((by ipra_ring : Γ ⊢[PRAAx] d*(m*t) ≐ (d*m)*t).eqTrans (congrMul form.eqSymm (.eqRefl _))) target

private theorem next (Q K a b t u : PTm n) (h : Γ ⊢[PRAAx] admissible Q K a b t) (lim : Γ ⊢[PRAAx] le u Q)
    (prior : Γ ⊢[PRAAx] ap2 (sumF body) u (data K a b t) ≐ zero) :
    Γ ⊢[PRAAx] inst2 body u (data K a b t) ≐ zero := by
  refine (entry u K a b t).eqTrans ?_
  refine (zero_or_succ u).orE ?_ ?_
  · exact (congrMul ((Common.congrSg Prf.hyp0).eqTrans sg_zero) (.eqRefl _)).eqTrans (zero_mul _)
  · have hp := Common.one_le_of_pos (Prf.hyp0 : (u ≐ succ (pred u))::Γ ⊢[PRAAx] u ≐ succ (pred u))
    refine (positive_bad u K a b t hp).eqTrans ?_
    refine (eq_or_ne u one).orE ?_ ?_
    · have stage := (congrMul (Prf.hyp0 : (u ≐ one)::(u ≐ succ (pred u))::Γ ⊢[PRAAx] u ≐ one) (.eqRefl t)).eqTrans (one_mul t)
      exact move one u K a b t _ Prf.hyp0.eqSymm stage.eqSymm (initial Q K a b t h.wk.wk)
    · exact factor_case Q K a b t u h.wk.wk (two_le_of_ne hp.wk Prf.hyp0) lim.wk.wk prior.wk.wk

/-- Every positive modulus satisfying the two finite root budgets has
a signed numerator margin corresponding to 1/(4Q³). -/
theorem numerator (Q K a b t : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) (ha : Γ ⊢[PRAAx] le one a)
    (ab : Γ ⊢[PRAAx] le a b) (half : Γ ⊢[PRAAx] le b (two*a)) (ht : Γ ⊢[PRAAx] le one t)
    (clock : Γ ⊢[PRAAx] le (num 512*pw Q (num 3)*((Q*t)*(Q*t))) (unit K))
    (weight : Γ ⊢[PRAAx] le (num 128*pw Q (num 4)*rootWeight K a b t) (unit K)) :
    Γ ⊢[PRAAx] le (b*unit K+num 4*Q*Q*weightedMass Q K a b (Q*t)) (num 4*Q*Q*boundary Q K a b (Q*t)) := by
  have h : Γ ⊢[PRAAx] admissible Q K a b t := .andI hQ (.andI ha (.andI ab (.andI half (.andI ht (.andI clock weight)))))
  let sh (u : PTm n) := Syn.shift u
  have hs : Γ.map Fm.shift ⊢[PRAAx] admissible (sh Q) (sh K) (sh a) (sh b) (sh t) := by
    simpa only [Fm.shift,sh,Syn.shift,subst_admissible] using h.shift
  let P := ap2 (sumF body) (var 0) (sh (data K a b t)) ≐ zero
  have all : Γ ⊢[PRAAx] P.subst (Syn.inst (succ Q)) := by
    apply qfIndAtMost (P := P) (N := succ Q) (le_refl _) trivial
    · ipra_ind_simp [P,sh,subst_ap2,Syn.subst_inst_shift]
      exact sum_zero body _
    · ipra_ind_simp [P,sh,subst_ap2,subst_repl_shift]
      refine .impI ?_
      let i : PTm (n+1) := var 0
      let Δ := lt i (sh (succ Q)) :: P :: Γ.map Fm.shift
      have prev : Δ ⊢[PRAAx] P := Prf.hyp1
      have lim : Δ ⊢[PRAAx] le i (sh Q) := Common.le_of_lt_succ (by
        simpa only [Δ,lt,sh,Syn.shift,PTm.subst_succ] using (Prf.hyp0 : Δ ⊢[PRAAx] lt i (sh (succ Q))))
      have inner : Δ ⊢[PRAAx] ap2 (sumF body) i (data (sh K) (sh a) (sh b) (sh t)) ≐ zero := by
        simpa only [P,i,sh,Syn.shift,subst_data] using prev
      have active := next _ _ _ _ _ _ hs.wk.wk lim inner
      have step := (sum_succ' body i (data (sh K) (sh a) (sh b) (sh t))).eqTrans
        ((congrAdd inner active).eqTrans (add_zero _))
      simpa only [Δ,P,i,sh,Syn.shift,subst_data,PTm.subst_succ] using step
  have sum : Γ ⊢[PRAAx] ap2 (sumF body) (succ Q) (data K a b t) ≐ zero := by
    ipra_simpa_inst [P,sh,subst_ap2,Fm.subst_eq,PTm.subst_zero] using all
  exact (positive_bad Q K a b t hQ).eqSymm.eqTrans ((entry Q K a b t).eqSymm.eqTrans (sum_zero_elim_last body sum))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRealAllModuliFloor
