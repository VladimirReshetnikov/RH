import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRealSievedMass
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.PrincipalPrimePrefix
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.CoprimeModulus

/-! At any positive base modulus q, sieving its real prefix by a new
prime p removes the actual weighted prefix on p-multiples. The scaled
shorter q-prefix approximates this removal in both directions. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRealFreshPrimeSieve

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (cop_left)
open LeanProofs.IPRA.AnalyticNumberTheory.CoprimeModulus (cop_mul_bit)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_mul)
open LeanProofs.IPRA.DiophantineNumberTheory.GcdNormalize (congrGcd)
open GaussianCoefficientNameBounds (unit subst_unit unit_positive)
open PrincipalRealAxisHead (mass mass_succ mass_zero subst_mass)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (quo_succ_readback)
open ChangedLevelPrimePrefix (coprime_right nonunit_multiple)
variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

private def comparison (q K a b d H : PTm n) : Fm PTm n :=
  let D := unit K
  let L := quo H d
  let A := D*mass (q*d) K a b H+rootWeight K a b d*mass q K a b L
  let B := D*mass q K a b H
  le A (B+D*L) ⋏ le B (A+num 3*D*L)

ipra_subst comparison [Fm.subst_and,subst_le,PTm.subst_add,PTm.subst_mul,subst_mass,subst_unit,subst_rootWeight,
  PTm.subst_zero,PTm.subst_succ,quo,subst_ap2,num]

private theorem at_index (q K a b H I : PTm n) (eq : Γ ⊢[PRAAx] H ≐ I) :
    Γ ⊢[PRAAx] mass q K a b H ≐ mass q K a b I := by
  ipra_congr (mass (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl q,.eqRefl K,.eqRefl a,.eqRefl b,eq] using [subst_mass]

private theorem local_weight (K a b d m Z : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hd : Γ ⊢[PRAAx] le one d) (hm : Γ ⊢[PRAAx] le one m) (hz : Γ ⊢[PRAAx] le Z one) :
    let D := unit K
    let x := rootWeight K a b d
    let y := rootWeight K a b m
    let w := rootWeight K a b (d*m)
    Γ ⊢[PRAAx] le (Z*x*y) (Z*D*w+D) ⋏ le (Z*D*w) (Z*x*y+num 3*D) := by
  intro D x y w
  have ph := PrincipalRealRootProduct.product K a b d m hb hd hm
  have dx : Γ ⊢[PRAAx] le x D := rw_le K a b d
  have dy : Γ ⊢[PRAAx] le y D := rw_le K a b m
  have hD : Γ ⊢[PRAAx] le one D := unit_positive K
  have up : Γ ⊢[PRAAx] le (D*w) (x*y+num 3*D) := by
    ipra_le sl ph.andE₂+sl dx+sl dy+sl hD
  refine .andI ?_ ?_
  · ipra_le 𝔞 Z*sl ph.andE₁+𝔞 D*sl hz
  · ipra_le 𝔞 Z*sl up+3*𝔞 D*sl hz

private theorem same_mask (q d i : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] prime d)
    (off : Γ ⊢[PRAAx] neg (rem (succ i) d ≐ zero)) :
    Γ ⊢[PRAAx] eqb (gcd (succ i) (q*d)) one ≐ eqb (gcd (succ i) q) one := by
  have cop := coprime_right hp (Common.succ_pos i) off
  refine (eq_or_ne (gcd (succ i) q) one).orE ?_ ?_
  · exact (eqb_of_eq (coprime_mul (Common.succ_pos i) Prf.hyp0 cop.wk)).eqTrans (eqb_of_eq Prf.hyp0).eqSymm
  · have ne : neg (gcd (succ i) q ≐ one) :: Γ ⊢[PRAAx] neg (gcd (succ i) (q*d) ≐ one) :=
      .impI (.impE Prf.hyp1 (cop_left (Common.pos_of_one_le hq.wk.wk) Prf.hyp0))
    exact (eqb_of_ne ne).eqTrans (eqb_of_ne Prf.hyp0).eqSymm

private theorem advance (q K a b d H : PTm n) (hb : Γ ⊢[PRAAx] le one b) (hq : Γ ⊢[PRAAx] le one q)
    (hp : Γ ⊢[PRAAx] prime d) (fresh : Γ ⊢[PRAAx] gcd d q ≐ one)
    (prev : Γ ⊢[PRAAx] comparison q K a b d H) : Γ ⊢[PRAAx] comparison q K a b d (succ H) := by
  let D := unit K
  let L := quo H d
  let N := succ H
  have hd := le_trans Common.one_le_two hp.andE₁
  have hd' := Common.pos_of_one_le hd
  have read := quo_succ_readback H d (Γ := Γ)
  have mq := mass_succ q K a b H (Γ := Γ)
  have md := mass_succ (q*d) K a b H (Γ := Γ)
  refine (eq_or_ne (rem N d) zero).orE ?_ ?_
  · let Δ := (rem N d ≐ zero) :: Γ
    have dv : Δ ⊢[PRAAx] dvd d N := Prf.hyp0
    have bn := eqb_of_ne (nonunit_multiple (q := q) hp.wk dv)
    have idx : Δ ⊢[PRAAx] quo N d ≐ succ L := read.wk.eqTrans
      ((congrAdd (.eqRefl _) (eqb_of_eq dv)).eqTrans (by ipra_ring))
    have dom : Δ ⊢[PRAAx] N ≐ d*succ L :=
      (div_mod_at (x := N) hd'.wk).andE₁.eqTrans ((congrAdd (congrMul (.eqRefl d) idx) dv).eqTrans (add_zero _))
    have eW : Δ ⊢[PRAAx] rootWeight K a b N ≐ rootWeight K a b (d*succ L) := by
      ipra_congr (rootWeight (var 0) (var 1) (var 2) (var 3) : PTm 4)
        with [.eqRefl K,.eqRefl a,.eqRefl b,dom] using [subst_rootWeight]
    let Z := eqb (gcd (succ L) q) one
    have eqB : Δ ⊢[PRAAx] eqb (gcd N q) one ≐ Z :=
      (LeanProofs.IPRA.AnalyticNumberTheory.Euler.congrEqb (congrGcd dom (.eqRefl _)) (.eqRefl _)).eqTrans
        ((cop_mul_bit (Common.pos_of_one_le hq.wk)).eqTrans ((congrMul (eqb_of_eq fresh.wk) (.eqRefl _)).eqTrans (one_mul _)))
    have small := local_weight (Γ := Δ) K a b d (succ L) Z hb.wk hd.wk (Common.one_le_succ _) (Common.eqb_le_one _ _)
    have ed := natEq (md.wk.eqTrans ((congrAdd (.eqRefl _) (congrMul bn (.eqRefl _))).eqTrans
      ((congrAdd (.eqRefl _) (zero_mul _)).eqTrans (add_zero _))))
    have eq := natEq (mq.wk.eqTrans (congrAdd (.eqRefl _) (congrMul eqB eW)))
    have el := natEq ((at_index q K a b _ _ idx).eqTrans (mass_succ q K a b L))
    have ei := natEq idx
    unfold comparison at prev ⊢
    refine .andI ?_ ?_
    · ipra_le sl prev.wk.andE₁+sl small.andE₁ using
        try dsimp only [L,N,Z] at *
        try ipra_simps
        rw [ed,eq,el,ei]
        ring
    · ipra_le sl prev.wk.andE₂+sl small.andE₂ using
        try dsimp only [L,N,Z] at *
        try ipra_simps
        rw [ed,eq,el,ei]
        ring
  · let Δ := neg (rem N d ≐ zero) :: Γ
    have idx : Δ ⊢[PRAAx] quo N d ≐ L := read.wk.eqTrans
      ((congrAdd (.eqRefl _) (eqb_of_ne (Prf.hyp0 : Δ ⊢[PRAAx] neg (rem N d ≐ zero)))).eqTrans (add_zero _))
    have ed := natEq (md.wk.eqTrans (congrAdd (.eqRefl _) (congrMul (same_mask q d H hq.wk hp.wk Prf.hyp0) (.eqRefl _))))
    have eq := natEq (Γ := Δ) mq.wk
    have el := natEq (at_index q K a b _ _ idx)
    have ei := natEq idx
    unfold comparison at prev ⊢
    refine .andI ?_ ?_
    · ipra_le sl prev.wk.andE₁ using
        try dsimp only [L,N] at *
        try ipra_simps
        rw [ed,eq,el,ei]
        ring
    · ipra_le sl prev.wk.andE₂ using
        try dsimp only [L,N] at *
        try ipra_simps
        rw [ed,eq,el,ei]
        ring

/-- The prime-multiple mass removed from a q-prefix is approximated
by its scaled shorter q-prefix, with at most one unit per multiple
below and three units per multiple above. -/
theorem aligned (q K a b d L : PTm n) (hb : Γ ⊢[PRAAx] le one b) (hq : Γ ⊢[PRAAx] le one q)
    (hp : Γ ⊢[PRAAx] prime d) (fresh : Γ ⊢[PRAAx] gcd d q ≐ one) :
    let D := unit K
    let A := D*mass (q*d) K a b (d*L)+rootWeight K a b d*mass q K a b L
    let B := D*mass q K a b (d*L)
    Γ ⊢[PRAAx] le A (B+D*L) ⋏ le B (A+num 3*D*L) := by
  intro D A B
  let sh (t : PTm n) := Syn.shift t
  have all : Γ ⊢[PRAAx] .all (comparison (sh q) (sh K) (sh a) (sh b) (sh d) (var 0)) := by
    ipra_qfind (by simp [comparison,le,Fm.QF]) [sh,subst_comparison]
    · have idx := quo_zero (Γ := Γ) d
      have el := natEq ((at_index q K a b _ _ idx).eqTrans (mass_zero q K a b))
      have ed := natEq (mass_zero (Γ := Γ) (q*d) K a b)
      have eq := natEq (mass_zero (Γ := Γ) q K a b)
      have ei := natEq idx
      unfold comparison
      apply Prf.andI <;> apply le_of_eq_add (d := zero) <;> apply deriveNat <;> ipra_simps <;> rw [ed,eq,el,ei] <;> ring
    · have hs : Γ.map Fm.shift ⊢[PRAAx] prime (sh d) := by simpa [sh,Fm.shift,Syn.shift] using hp.shift
      have fs : Γ.map Fm.shift ⊢[PRAAx] gcd (sh d) (sh q) ≐ one := by simpa only [sh,Fm.shift,Syn.shift,Fm.subst_eq,LeanProofs.IPRA.AnalyticNumberTheory.SievePairSum.subst_gcd',subst_ap2,one,PTm.subst_succ,PTm.subst_zero] using fresh.shift
      exact advance _ _ _ _ _ _ (Order.shift_one_le hb).wk (Order.shift_one_le hq).wk hs.wk fs.wk Prf.hyp0
  have h : Γ ⊢[PRAAx] comparison q K a b d (d*L) := by ipra_simpa_inst [sh,subst_comparison] using all.allE (d*L)
  have idx := Division.quo_eq_mul (Common.pos_of_one_le (le_trans Common.one_le_two hp.andE₁)) (.eqRefl (d*L))
  have eA := congrAdd (.eqRefl (D*mass (q*d) K a b (d*L))) (congrMul (.eqRefl (rootWeight K a b d)) (at_index q K a b _ _ idx))
  exact .andI (le_congr eA (congrAdd (.eqRefl _) (congrMul (.eqRefl _) idx)) h.andE₁)
    (le_congr (.eqRefl _) (congrAdd eA (congrMul (.eqRefl _) idx)) h.andE₂)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRealFreshPrimeSieve
