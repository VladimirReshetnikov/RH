import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.BehrendDyadicGenerator
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.BehrendShellPlaces
import IPRADerivations.Foundations.PrimitiveScaling

/-! Read the dyadic generator and marked places at the original
(q_1=q_0(3ell_0,2^s)) and (g=1+3ell_0 q_0). -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.BehrendOriginalPlaces

open_ipra
open LeanProofs.IPRA.Foundations.PrimitiveScaling (gcd_congr')
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_pow_congr rem_mul_congr_both)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val cof_eq cof_eq_succ_pred cof_not_dvd)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (not_val_lt)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (ord pw_one_base gcd_pos_right)
open LeanProofs.IPRA.AnalyticNumberTheory.Euler (gcd_remainder_left)
open LeanProofs.IPRA.AnalyticNumberTheory.CrtBijection (rem_small)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
  (eq_of_dvd' dvd_of_eq' dvd_le' eq_one_of_dvd_one coprime_mul)
open BehrendDyadicGenerator (level generator level_power order_at_level generator_coprime)
open BehrendShellPlaces (places representative)
open BehrendDigitShell (shellCount)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def l0 (d : PTm n) : PTm n := pw (num 3) d

def coefficient (d : PTm n) : PTm n := num 3*l0 d

def q1 (q0 d s : PTm n) : PTm n := q0*(coefficient d*pw two s)

def placeGenerator (q0 d : PTm n) : PTm n := one+coefficient d*q0

def dyadicIndex (q0 : PTm n) : PTm n := monus (val two q0) two

def dyadicUnit (q0 : PTm n) : PTm n := quo q0 (pw two (val two q0))

def dyadicModulus (q0 s : PTm n) : PTm n := level (dyadicIndex q0) s

private theorem rem_two_of_not_dvd (x : PTm n) (h : Γ ⊢[PRAAx] neg (dvd two x)) :
    Γ ⊢[PRAAx] rem x two ≐ one := by
  let r := rem x two
  have small := (div_mod (Γ := Γ) x one).andE₂
  refine .orE (zero_or_succ r) (.botE _ (.impE h.wk Prf.hyp0)) ?_
  exact le_antisymm (Order.le_of_lt_succ small.wk) (Common.one_le_of_pos Prf.hyp0)

/-- Read the exact dyadic factor and positive odd cofactor from the
original modulus. -/
theorem base_dyadic_factor (q0 : PTm n) (qPos : Γ ⊢[PRAAx] q0 ≐ succ (pred q0))
    (fourDiv : Γ ⊢[PRAAx] dvd (two*two) q0) :
    Γ ⊢[PRAAx] q0 ≐ level (dyadicIndex q0) zero*dyadicUnit q0 ⋏
      rem (dyadicUnit q0) two ≐ one := by
  let v := val two q0
  let k := dyadicIndex q0
  let u := dyadicUnit q0
  have twoLe : Γ ⊢[PRAAx] le two (two : PTm n) := le_refl two
  have four : Γ ⊢[PRAAx] pw two two ≐ (two : PTm n)*two :=
    (pw_succ two one).eqTrans (congrMul (Common.pw_one two) (.eqRefl two))
  have fourPos : Γ ⊢[PRAAx] pw two two ≐ succ (pred (pw two two)) :=
    Common.pos_of_one_le (pw_one_le Common.one_le_two two)
  have h : Γ ⊢[PRAAx] le two v := by
    have fact := eq_of_dvd' fourPos (dvd_congr_left four.eqSymm fourDiv)
    exact .orE (lt_or_le v two) (not_val_lt twoLe.wk qPos.wk fact.wk Prf.hyp0) Prf.hyp0
  have split : Γ ⊢[PRAAx] v ≐ succ (succ k) := by
    refine (eq_add_of_le h).eqTrans ?_
    dsimp only [k,dyadicIndex,v]
    ipra_ring
  have lv : Γ ⊢[PRAAx] pw two v ≐ level k zero :=
    (congrPw (.eqRefl two) (split.eqTrans (congrSucc (congrSucc (add_zero k).eqSymm)))).eqTrans
      (level_power k zero).eqSymm
  exact .andI ((cof_eq twoLe).eqTrans (congrMul lv (.eqRefl u)))
    (rem_two_of_not_dvd u (cof_not_dvd twoLe qPos))

private theorem coefficient_odd (d u : PTm n) (odd : Γ ⊢[PRAAx] rem u two ≐ one) :
    Γ ⊢[PRAAx] rem (coefficient d*u) two ≐ one := by
  have tPos : Γ ⊢[PRAAx] (two : PTm n) ≐ succ (pred two) := Common.succ_pos one
  have remOne := rem_small (Γ := Γ) tPos (le_refl two)
  have three : Γ ⊢[PRAAx] rem (num 3) two ≐ rem one two := by
    have e : Γ ⊢[PRAAx] (num 3 : PTm n) ≐ one+two*one := by ipra_ring
    exact (congrAp2 remF e (.eqRefl two)).eqTrans
      (LeanProofs.IPRA.Division.div_mod_add_mul (x := one) (k := one) tPos).andE₂
  have powOdd := (rem_pow_congr tPos three d).eqTrans (congrAp2 remF (pw_one_base d) (.eqRefl two))
  have cp : Γ ⊢[PRAAx] rem (coefficient d) two ≐ rem one two :=
    (rem_mul_congr_both tPos three powOdd).eqTrans
      (congrAp2 remF (one_mul one) (.eqRefl two))
  exact (rem_mul_congr_both tPos cp (odd.eqTrans remOne.eqSymm)).eqTrans
    ((congrAp2 remF (one_mul one) (.eqRefl two)).eqTrans remOne)

private theorem level_multiply (k s : PTm n) :
    Γ ⊢[PRAAx] level k s ≐ level k zero*pw two s := by
  unfold level
  have hp : Γ ⊢[PRAAx] pw two (k+s) ≐ pw two (k+zero)*pw two s :=
    (pw_add two k s).eqTrans (congrMul (congrPw (.eqRefl two) (add_zero k).eqSymm) (.eqRefl _))
  ipra_lc 𝔞 ((two : PTm n)*two) * natEq hp

private theorem gcd_one (p : PTm n) (hp : Γ ⊢[PRAAx] p ≐ succ (pred p)) :
    Γ ⊢[PRAAx] gcd one p ≐ one := by
  have h : Γ ⊢[PRAAx] gcd one p ≐ succ (pred (gcd one p)) := gcd_pos_right hp
  exact eq_one_of_dvd_one h (gcd_dvd_at h).andE₁

/-- The exact dyadic modulus divides the full place modulus and the
original generator has order (2^s) in that class. The original
generator is also a unit modulo the full place modulus. -/
theorem generator_guards (q0 d s : PTm n) (qPos : Γ ⊢[PRAAx] q0 ≐ succ (pred q0))
    (fourDiv : Γ ⊢[PRAAx] dvd (two*two) q0) :
    Γ ⊢[PRAAx] dvd (dyadicModulus q0 s) (q1 q0 d s) ⋏
      (ord (placeGenerator q0 d) (dyadicModulus q0 s) ≐ pw two s) ⋏
      (gcd (placeGenerator q0 d) (dyadicModulus q0 s) ≐ one) ⋏
      gcd (placeGenerator q0 d) (q1 q0 d s) ≐ one := by
  let k := dyadicIndex q0
  let u := dyadicUnit q0
  let A := coefficient d*u
  let g := placeGenerator q0 d
  let M := dyadicModulus q0 s
  let Q := q1 q0 d s
  have bits := base_dyadic_factor q0 qPos fourDiv
  have odd := coefficient_odd d u bits.andE₂
  have split : Γ ⊢[PRAAx] q0 ≐ level k zero*u := bits.andE₁
  have multiply := level_multiply (Γ := Γ) k s
  have readQ : Γ ⊢[PRAAx] Q ≐ M*A := by
    dsimp only [Q,q1,M,dyadicModulus,A]
    ipra_lc 𝔞 (coefficient d) * 𝔞 (pw two s) * natEq split -
      𝔞 (coefficient d) * 𝔞 u * natEq multiply
  have readG : Γ ⊢[PRAAx] g ≐ generator k A := by
    dsimp only [g,placeGenerator,generator,A]
    ipra_lc 𝔞 (coefficient d) * natEq split
  have posM : Γ ⊢[PRAAx] M ≐ succ (pred M) := by
    apply Common.pos_of_one_le
    exact le_congr (.eqRefl _) (level_power k s).eqSymm
      (pw_one_le Common.one_le_two (succ (succ (k+s))))
  have ordRead : Γ ⊢[PRAAx] ord g M ≐ ord (generator k A) M := by
    simpa [inst2,ord,LeanProofs.IPRA.AnalyticNumberTheory.Order.mu] using
      congrInst2 (ord (var 0) (var 1) : PTm 2) readG (.eqRefl M)
  have copM := (gcd_congr' readG (.eqRefl M)).eqTrans (generator_coprime k A s)
  have uPos : Γ ⊢[PRAAx] u ≐ succ (pred u) := cof_eq_succ_pred (le_refl two) qPos
  have aPos : Γ ⊢[PRAAx] A ≐ succ (pred A) :=
    Common.pos_of_one_le (Common.one_le_mul _ _
      (Common.one_le_mul _ _ (Common.one_le_succ two) (pw_one_le (Common.one_le_succ two) d))
      (Common.one_le_of_pos uPos))
  have gOne : Γ ⊢[PRAAx] rem g A ≐ rem one A := by
    have eq : Γ ⊢[PRAAx] g ≐ one+A*level k zero := readG.eqTrans
      (congrAdd (.eqRefl one) (mul_comm _ _))
    exact (congrAp2 remF eq (.eqRefl A)).eqTrans
      (LeanProofs.IPRA.Division.div_mod_add_mul (x := one) (k := level k zero) aPos).andE₂
  have copA := (gcd_remainder_left aPos g).eqSymm.eqTrans
    ((gcd_congr' gOne (.eqRefl A)).eqTrans ((gcd_remainder_left aPos one).eqTrans (gcd_one A aPos)))
  have gPos : Γ ⊢[PRAAx] g ≐ succ (pred g) :=
    Common.pos_of_one_le (le_add_right one (coefficient d*q0))
  exact .andI (dvd_of_eq' posM readQ) (.andI (ordRead.eqTrans (order_at_level k A s odd))
    (.andI copM ((gcd_congr' (.eqRefl g) readQ).eqTrans (coprime_mul gPos copM copA))))


/-- The original Behrend radix bound (2ell_0 H). -/
def radix (H d : PTm n) : PTm n := (two*l0 d)*H

def placeList (N H q0 d s : PTm n) : PTm n :=
  places N H (radix H d) (placeGenerator q0 d) (q1 q0 d s)

theorem place_list_length (N H q0 d s : PTm n) :
    Γ ⊢[PRAAx] length (placeList N H q0 d s) ≐ shellCount N H :=
  BehrendShellPlaces.length_eq _ _ _ _ _

theorem place_list_count (N H q0 d s : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] le (pw H N) ((N*(H*H))*length (placeList N H q0 d s)) :=
  BehrendShellPlaces.length_bound _ _ _ _ _ hN hH

theorem q1_large (q0 d s : PTm n) (qPos : Γ ⊢[PRAAx] q0 ≐ succ (pred q0))
    (fourDiv : Γ ⊢[PRAAx] dvd (two*two) q0) :
    Γ ⊢[PRAAx] le two (q1 q0 d s) := by
  have levelPositive : Γ ⊢[PRAAx] le one (coefficient d*pw two s) :=
    Common.one_le_mul _ _
      (Common.one_le_mul _ _ (Common.one_le_succ two) (pw_one_le (Common.one_le_succ two) d))
      (pw_one_le Common.one_le_two s)
  have h4 : Γ ⊢[PRAAx] le two ((two : PTm n)*two) :=
    le_congr (Common.mul_one_right two) (.eqRefl _)
      (Common.mul_le_mul (le_refl two) Common.one_le_two)
  have fourPos := Common.pos_of_one_le (le_trans Common.one_le_two h4)
  have q0Large := le_trans h4 (dvd_le' fourPos fourDiv qPos)
  exact le_congr (Common.mul_one_right two) (.eqRefl _)
    (Common.mul_le_mul q0Large levelPositive)

/-- Each actual marked place is a unit in range and has its
prescribed class modulo the original (q_0). -/
theorem place_list_member (N H q0 d s r : PTm n)
    (qPos : Γ ⊢[PRAAx] q0 ≐ succ (pred q0)) (fourDiv : Γ ⊢[PRAAx] dvd (two*two) q0)
    (hr : Γ ⊢[PRAAx] lt r (shellCount N H)) :
    let p := entry (placeList N H q0 d s) r
    Γ ⊢[PRAAx] lt p (q1 q0 d s) ⋏ (gcd p (q1 q0 d s) ≐ one) ⋏ rem (p+one) q0 ≐ zero := by
  intro p
  let g := placeGenerator q0 d
  let Q := q1 q0 d s
  let e := entry (BehrendShellExponents.exponents N H (radix H d)) r
  have gPos : Γ ⊢[PRAAx] g ≐ succ (pred g) :=
    Common.pos_of_one_le (le_add_right one (coefficient d*q0))
  have Qlarge := q1_large q0 d s qPos fourDiv
  have Qpos : Γ ⊢[PRAAx] Q ≐ succ (pred Q) :=
    Common.pos_of_one_le (le_trans Common.one_le_two Qlarge)
  have gCop := (generator_guards q0 d s qPos fourDiv).andE₂.andE₂.andE₂
  have units := BehrendShellPlaces.representative_unit g e Q gPos Qlarge gCop
  have read : Γ ⊢[PRAAx] p ≐ representative g e Q :=
    BehrendShellPlaces.place_at N H (radix H d) g Q r hr
  have qDiv : Γ ⊢[PRAAx] dvd q0 Q := dvd_of_eq' qPos (.eqRefl Q)
  have gEq : Γ ⊢[PRAAx] g ≐ one+q0*coefficient d :=
    congrAdd (.eqRefl one) (mul_comm _ _)
  have gClass := (congrAp2 remF gEq (.eqRefl q0)).eqTrans
    (LeanProofs.IPRA.Division.div_mod_add_mul (x := one) (k := coefficient d) qPos).andE₂
  have cl := BehrendShellPlaces.representative_class g e Q q0 Qpos qPos qDiv gClass
  exact .andI (lt_congr read.eqSymm (.eqRefl Q) units.andE₁)
    (.andI ((gcd_congr' read (.eqRefl Q)).eqTrans units.andE₂)
      ((congrAp2 remF (congrAdd read (.eqRefl one)) (.eqRefl q0)).eqTrans cl))

/-- The live marked places are distinct as soon as the original
radix size fits within the exact dyadic order. -/
theorem place_list_distinct (N H q0 d s r t : PTm n)
    (hH : Γ ⊢[PRAAx] le one H)
    (qPos : Γ ⊢[PRAAx] q0 ≐ succ (pred q0)) (fourDiv : Γ ⊢[PRAAx] dvd (two*two) q0)
    (room : Γ ⊢[PRAAx] le (pw (radix H d) N) (pw two s))
    (hr : Γ ⊢[PRAAx] lt r t) (ht : Γ ⊢[PRAAx] lt t (shellCount N H)) :
    Γ ⊢[PRAAx] neg (entry (placeList N H q0 d s) r ≐ entry (placeList N H q0 d s) t) := by
  let M := dyadicModulus q0 s
  let Q := q1 q0 d s
  have g := generator_guards q0 d s qPos fourDiv
  have modPos : Γ ⊢[PRAAx] M ≐ succ (pred M) := by
    apply Common.pos_of_one_le
    exact le_congr (.eqRefl _) (level_power (dyadicIndex q0) s).eqSymm
      (pw_one_le Common.one_le_two (succ (succ (dyadicIndex q0+s))))
  have Qpos : Γ ⊢[PRAAx] Q ≐ succ (pred Q) :=
    Common.pos_of_one_le (le_trans Common.one_le_two (q1_large q0 d s qPos fourDiv))
  have hB : Γ ⊢[PRAAx] le H (radix H d) :=
    le_congr (one_mul H) (.eqRefl _) (Common.mul_le_mul
      (Common.one_le_mul _ _ Common.one_le_two (pw_one_le (Common.one_le_succ two) d)) (le_refl H))
  exact BehrendShellPlaces.places_distinct N H (radix H d) (placeGenerator q0 d) Q M r t
    hH hB Qpos modPos g.andE₁ g.andE₂.andE₂.andE₁
    (le_congr (.eqRefl _) g.andE₂.andE₁.eqSymm room) hr ht

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.BehrendOriginalPlaces
