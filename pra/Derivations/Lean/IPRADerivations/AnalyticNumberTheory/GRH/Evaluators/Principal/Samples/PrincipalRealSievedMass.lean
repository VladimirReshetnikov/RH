import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRealRootProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRealLeftPrefix
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.Totient

/-! The common-clock mass removed by sieving at d includes every
multiple of d. The lower comparison with the scaled shorter prefix
loses only one dyadic integer unit per multiple. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRealSievedMass

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_one_of_coprime_dvd gcd_comm_one)
open GaussianCoefficientNameBounds (unit subst_unit unit_positive)
open PrincipalRealAxisHead (mass mass_succ mass_zero subst_mass)
open PrincipalRealLeftPrefix (step_mass)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (quo_succ_readback)
variable {n : ℕ} {Γ : List (Fm PTm n)}

private def removed (K a b d H : PTm n) : Fm PTm n :=
  let D := unit K
  let L := quo H d
  le (D*mass d K a b H+rootWeight K a b d*mass one K a b L) (D*mass one K a b H+D*L)

ipra_subst removed [subst_le,PTm.subst_add,PTm.subst_mul,subst_mass,subst_unit,subst_rootWeight,
  PTm.subst_zero,PTm.subst_succ,quo,subst_ap2]

private theorem at_index (q K a b H I : PTm n) (eq : Γ ⊢[PRAAx] H ≐ I) :
    Γ ⊢[PRAAx] mass q K a b H ≐ mass q K a b I := by
  ipra_congr (mass (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl q,.eqRefl K,.eqRefl a,.eqRefl b,eq] using [subst_mass]

private theorem advance (K a b d H : PTm n) (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le two d)
    (prev : Γ ⊢[PRAAx] removed K a b d H) : Γ ⊢[PRAAx] removed K a b d (succ H) := by
  let D := unit K
  let L := quo H d
  let N := succ H
  let w := rootWeight K a b N
  have hd' := Common.pos_of_one_le (le_trans Common.one_le_two hd)
  have read := quo_succ_readback H d (Γ := Γ)
  have mq := mass_succ d K a b H (Γ := Γ)
  have mo := step_mass K a b H (Γ := Γ)
  refine (eq_or_ne (rem N d) zero).orE ?_ ?_
  · let Δ := (rem N d ≐ zero) :: Γ
    have dv : Δ ⊢[PRAAx] dvd d N := Prf.hyp0
    have nb : Δ ⊢[PRAAx] neg (gcd N d ≐ one) := by
      refine .impI ?_
      have oneD := eq_one_of_coprime_dvd hd'.wk.wk (gcd_comm_one hd'.wk.wk Prf.hyp0) dv.wk
      exact not_succ_le_self one _ (le_congr (.eqRefl _) oneD hd.wk.wk)
    have bo := eqb_of_ne nb
    have q : Δ ⊢[PRAAx] quo N d ≐ succ L := read.wk.eqTrans
      ((congrAdd (.eqRefl _) (eqb_of_eq (Prf.hyp0 : Δ ⊢[PRAAx] rem N d ≐ zero))).eqTrans (by ipra_ring))
    have dom : Δ ⊢[PRAAx] N ≐ d*succ L :=
      (div_mod_at (x := N) hd'.wk).andE₁.eqTrans ((congrAdd (congrMul (.eqRefl d) q) Prf.hyp0).eqTrans (add_zero _))
    have eW : Δ ⊢[PRAAx] rootWeight K a b N ≐ rootWeight K a b (d*succ L) := by
      ipra_congr (rootWeight (var 0) (var 1) (var 2) (var 3) : PTm 4)
        with [.eqRefl K,.eqRefl a,.eqRefl b,dom] using [subst_rootWeight]
    have mQ := (at_index one K a b _ _ q).eqTrans (step_mass K a b L)
    have scale := (PrincipalRealRootProduct.product (Γ := Δ) K a b d (succ L) hb.wk (le_trans Common.one_le_two hd.wk) (Common.one_le_succ _)).andE₁
    have wq := natEq (mq.wk.eqTrans ((congrAdd (.eqRefl _) (congrMul bo (.eqRefl _))).eqTrans
      ((congrAdd (.eqRefl _) (zero_mul _)).eqTrans (add_zero _))))
    have wo := natEq (Γ := Δ) mo.wk
    have wl := natEq mQ
    have qq := natEq q
    have ew := natEq eW
    unfold removed at prev ⊢
    ipra_le sl prev.wk+sl scale using
      try dsimp only [N,L] at *
      try ipra_simps
      rw [wq,wo,wl,qq,ew]
      ring
  · let Δ := neg (rem N d ≐ zero) :: Γ
    have q : Δ ⊢[PRAAx] quo N d ≐ L := read.wk.eqTrans
      ((congrAdd (.eqRefl _) (eqb_of_ne (Prf.hyp0 : Δ ⊢[PRAAx] neg (rem N d ≐ zero)))).eqTrans (add_zero _))
    have mQ := natEq (at_index one K a b _ _ q)
    have wq := natEq (Γ := Δ) mq.wk
    have wo := natEq (Γ := Δ) mo.wk
    have qq := natEq q
    have scale := Common.eqb_le_one (Γ := Δ) (gcd N d) one
    unfold removed at prev ⊢
    ipra_le sl prev.wk+Groth.ι (IPRA.Q.mk Δ D)*Groth.ι (IPRA.Q.mk Δ w)*sl scale using
      try dsimp only [D,w,N,L] at *
      try ipra_simps
      rw [wq,wo,mQ,qq]
      ring

/-- The integer mass of the coprime prefix at an aligned cutoff, plus
the first-order contribution of its excluded multiples, fits the full
prefix up to L rounding units. This holds at every d≥2. -/
theorem aligned (K a b d L : PTm n) (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le two d) :
    let D := unit K
    Γ ⊢[PRAAx] le (D*mass d K a b (d*L)+rootWeight K a b d*mass one K a b L)
      (D*mass one K a b (d*L)+D*L) := by
  intro D
  let sh (t : PTm n) := Syn.shift t
  have all : Γ ⊢[PRAAx] .all (removed (sh K) (sh a) (sh b) (sh d) (var 0)) := by
    ipra_qfind (by simp [removed,le,Fm.QF]) [sh,subst_removed]
    · have q := quo_zero (Γ := Γ) d
      have x := natEq ((at_index one K a b _ _ q).eqTrans (mass_zero one K a b))
      have y := natEq (mass_zero (Γ := Γ) d K a b)
      have z := natEq (mass_zero (Γ := Γ) one K a b)
      have qq := natEq q
      unfold removed
      apply le_of_eq_add (d := zero)
      apply deriveNat
      ipra_simps
      rw [x,y,z,qq]
      ring
    · exact advance _ _ _ _ _ (Order.shift_one_le hb).wk (by simpa only [Fm.shift,Syn.shift,subst_le,two,one,PTm.subst_succ,PTm.subst_zero] using (Order.shift_le hd).wk) Prf.hyp0
  have h : Γ ⊢[PRAAx] removed K a b d (d*L) := by ipra_simpa_inst [sh,subst_removed] using all.allE (d*L)
  have q := Division.quo_eq_mul (Common.pos_of_one_le (le_trans Common.one_le_two hd)) (.eqRefl (d*L))
  exact le_congr (congrAdd (.eqRefl _) (congrMul (.eqRefl _) (at_index one K a b _ _ q)))
    (congrAdd (.eqRefl _) (congrMul (.eqRefl _) q)) h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRealSievedMass
