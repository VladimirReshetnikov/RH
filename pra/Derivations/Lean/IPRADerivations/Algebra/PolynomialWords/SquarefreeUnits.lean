import IPRADerivations.Algebra.PolynomialWords.ChineseRemainder
import IPRADerivations.Algebra.PolynomialWords.IrreducibleCertificate
import IPRADerivations.Combinatorics.GaussianBinomial

/-! # Divisibility of `Q`-factorials by quotient unit counts of squarefree monic polynomials

For any prime `p` (`le one (ap1 primeCode p)`) and any squarefree monic polynomial `(N, H)`
of positive degree `N ≥ 1` (`H < p^N`, `polySquarefree p N H` — definitionally identical at
`N = succ r` to `SpreadSplit.Labels.squarefree p r H`), proved in iPRA with zero `GRH/` imports:

- `pmul_fullWord_monic`: the product of two monic full words `(e₁, a)` and `(e₂, b)` at any
  width `M ≥ succ (e₁ + e₂)` is the monic full word `(e₁ + e₂, rem P (pw p (e₁ + e₂)))`;
- `polySquarefree`, `polySquarefreeBit`, `polySquarefreeBit_of_squarefree`,
  `squarefree_of_polySquarefreeBit`: bounded Boolean reflection of monic squarefreeness;
- `squarefree_factor_right`, `squarefree_factor_coprime`: if a squarefree monic polynomial
  factors as `(N, H) = (d, D) · (e, E)` (`d ≥ 1`, `e ≥ 1`), then `(e, E)` is squarefree and
  `(d, D)` does not divide `(e, E)` (`neg (rmod p (succ N) d D (fullWord p e E) ≐ zero)`);
- `least_irreducible_factor`: any reducible monic polynomial `(N, H)` (`N ≥ 1`,
  `monicIrreducibleBit p N H ≐ zero`) factors as `(N, H) = (d, D) · (e, E)` with `1 ≤ d < N`,
  `1 ≤ e < N`, `N ≐ d + e`, and `(d, D)` irreducible (`WordField.valid p d D`);
- `squarefree_units_dvd_qFactorial` and `squarefree_units_mul_quo`: for every squarefree
  monic polynomial `(N, H)` of degree `N ≥ 1` over `𝔽_p`, `QuotientUnits.units p N H` divides
  `GaussianBinomial.qFactorial p N` (`= ∏_{j=1}^N (p^j − 1)`):
  `qFactorial p N ≐ units p N H * quo (qFactorial p N) (units p N H)`;
- `squarefree_tuple_units_mul_quo`: for any `s`-indexed family `W : PTm 2` of squarefree monic
  polynomials `< p^N`, `∏_{i < s} units p N (W_i)` divides `pw (qFactorial p N) s` with exact
  quotient `∏_{i < s} quo (qFactorial p N) (units p N (W_i))`. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.Algebra.PolynomialWords.SquarefreeUnits

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Foundations.BoundedReflection
  (allB allB_zero allB_succ all_cases all_elim all_intro exB wit ex_cases ex_elim ex_intro
   ex_least ex_none guarded_eqb_read guarded_eqb_nonzero)
open HeckeColengthIrreducibleSearch (monicIrreducibleBit monic_irreducible_bit_le)
open HeckeColengthIrreducibleCertificate (monic_irreducible_word_of_no_proper_divisor)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd' dvd_mul' dvd_self')
open LeanProofs.IPRA.Combinatorics.GaussianBinomial
  (qFactorial subst_qFactorial qFactorial_congr qFactorial_last qBinom qBinom_add_mul)
open QuotientUnits (units subst_units unit_bounds field_units)
open ChineseRemainder (units_irreducible_factor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Monic polynomial products and widening -/

private theorem absurd_one_zero {m : ℕ} {Δ : List (Fm PTm m)} (φ : Fm PTm m)
    (h : Δ ⊢[PRAAx] (one : PTm m) ≐ zero) : Δ ⊢[PRAAx] φ :=
  .botE φ (succ_ne_zero (a := zero) h)

private theorem allB_eq_one_of_ne_zero {m : ℕ} {Δ : List (Fm PTm m)} (f : PTm 2) (B z : PTm m)
    (hne : Δ ⊢[PRAAx] neg (allB f B z ≐ zero)) :
    Δ ⊢[PRAAx] allB f B z ≐ one :=
  .orE (all_cases f B z) (.botE _ (hne.wk.impE Prf.hyp0)) Prf.hyp0

private theorem le_succ_add_succ {m : ℕ} {Δ : List (Fm PTm m)} {a b c : PTm m}
    (h : Δ ⊢[PRAAx] a + b ≐ c) :
    Δ ⊢[PRAAx] le (succ a + succ b) (succ (succ c)) :=
  le_congr (((add_succ (succ a) b).eqTrans (congrSucc (succ_add a b))).eqTrans
      (congrSucc (congrSucc h))).eqSymm
    (.eqRefl _) (le_refl _)

private theorem le_succ_add_succ_self {m : ℕ} {Δ : List (Fm PTm m)} (a b : PTm m) :
    Δ ⊢[PRAAx] le (succ a + succ b) (succ (succ (a + b))) :=
  le_succ_add_succ (.eqRefl (a + b))

private theorem dvd_of_eq_mul_local {a b q : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ succ (pred a)) (heq : Γ ⊢[PRAAx] b ≐ a * q) :
    Γ ⊢[PRAAx] dvd a b :=
  dvd_congr heq.eqSymm (dvd_mul' ha q (dvd_self' ha))

private theorem pmul_widen (q M₁ M₂ A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hM : Γ ⊢[PRAAx] le M₁ M₂)
    (hSmall : Γ ⊢[PRAAx] lt (pmul q M₂ A B) (pw q M₁)) :
    Γ ⊢[PRAAx] pmul q M₁ A B ≐ pmul q M₂ A B := by
  refine word_ext hq (pmul_lt _ _ _ _ hq) hSmall ?_
  simp only [shf_pmul]
  let Δ := lt (var 0) (Syn.shift M₁) :: Γ.map Fm.shift
  have hq' : Δ ⊢[PRAAx] le one (Syn.shift q) := (Order.shift_one_le hq).wk
  have hl : Δ ⊢[PRAAx] lt (var 0) (Syn.shift M₁) := Prf.hyp0
  have hi := lt_of_lt_of_le hl (Order.shift_le hM).wk
  exact (pmul_coef _ _ _ _ hq' hl).eqTrans (pmul_coef _ _ _ _ hq' hi).eqSymm

/-- The product of two monic full words `(e₁, a)` and `(e₂, b)` at any width
`M ≥ succ (e₁ + e₂)` is a monic full word of degree `e₁ + e₂`. -/
theorem pmul_fullWord_monic {p M e₁ e₂ a b : PTm n}
    (hp2 : Γ ⊢[PRAAx] le two p)
    (ha : Γ ⊢[PRAAx] lt a (pw p e₁)) (hb : Γ ⊢[PRAAx] lt b (pw p e₂))
    (hM : Γ ⊢[PRAAx] le (succ (e₁ + e₂)) M) :
    let P := pmul p M (fullWord p e₁ a) (fullWord p e₂ b)
    Γ ⊢[PRAAx] lt (rem P (pw p (e₁ + e₂))) (pw p (e₁ + e₂)) ⋏
      (P ≐ fullWord p (e₁ + e₂) (rem P (pw p (e₁ + e₂)))) := by
  intro P
  have hp := le_trans Common.one_le_two hp2
  have hP_lt : Γ ⊢[PRAAx] lt P (pw p (succ (e₁ + e₂))) :=
    pmul_low_of_le_succ hp (full_lt hp2 ha) (full_lt hp2 hb) (le_succ_add_succ_self e₁ e₂) hM
  have hltM : Γ ⊢[PRAAx] lt (e₁ + e₂) M := hM
  have htop : Γ ⊢[PRAAx] coef p P (e₁ + e₂) ≐ one := by
    refine (pmul_monic_top hp2 hb hltM (.allI (.impI (.impI ?_)))).eqTrans (full_top hp2 ha)
    rw [shf_fullWord]
    exact full_above (shift_two_le hp2).wk.wk (shift_lt_pw ha).wk.wk Prf.hyp1
  exact .andI (rem_pw_lt hp) (monic_of_top hp2 hP_lt htop)

/-! ## Squarefree monic polynomials and Boolean reflection -/

/-- Repeated-factor product `(X^e + a)² · (X^d + b)` at width `succ N`.
At `N = succ r`, this is definitionally identical (`rfl`) to `SpreadSplit.Labels.repeated p r e d a b`. -/
def polyRepeated (p N e d a b : PTm n) : PTm n :=
  let A := fullWord p e a
  let m := succ N
  pmul p m (pmul p m A A) (fullWord p d b)

/-- A monic polynomial `(N, H)` has no repeated monic factor `(e, a)²` of degree `e ≥ 1`.
At `N = succ r`, this is definitionally identical (`rfl`) to `SpreadSplit.Labels.squarefree p r H`. -/
def polySquarefree (p N H : PTm n) : Fm PTm n :=
  let sh := fun z : PTm n => Syn.shift (Syn.shift (Syn.shift z))
  Fm.all (.all (.all (
    let d := monus (sh N) (var 2 + var 2)
    le one (var 2) ⟶ le (var 2 + var 2) (sh N) ⟶
    lt (var 1) (pw (sh p) (var 2)) ⟶ lt (var 0) (pw (sh p) d) ⟶
    neg (polyRepeated (sh p) (sh N) (var 2) d (var 1) (var 0) ≐
      fullWord (sh p) (sh N) (sh H)))))

@[simp] theorem subst_polyRepeated {m : ℕ} (σ : Fin n → PTm m) (p N e d a b : PTm n) :
    Syn.subst σ (polyRepeated p N e d a b) =
      polyRepeated (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ e) (Syn.subst σ d)
        (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [polyRepeated, pmul, subst_four, subst_fullWord, ConciseIPRA.PTm.subst_succ]

ipra_subst polySquarefree [Syn.subst_shift, Syn.shift_subst, subst_polyRepeated, subst_fullWord, neg]

private def fullWordWrap (p N H : PTm n) : PTm n := fullWord p N H

private theorem subst_fullWordWrap {m : ℕ} (σ : Fin n → PTm m) (p N H : PTm n) :
    Syn.subst σ (fullWordWrap p N H) =
      fullWordWrap (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ H) := by
  simp only [fullWordWrap, subst_fullWord]

private def sqfInnerB : PTm 2 :=
  let z := var 1
  let p := fstT z
  let r1 := sndT z
  let N := fstT r1
  let r2 := sndT r1
  let H := fstT r2
  let r3 := sndT r2
  let e := fstT r3
  let a := sndT r3
  let d := monus N (e + e)
  monus one (eqb (polyRepeated p N e d a (var 0)) (fullWordWrap p N H))

private theorem sqfInnerB_at (p N H e a b : PTm n) :
    Γ ⊢[PRAAx] inst2 sqfInnerB b (pairT p (pairT N (pairT H (pairT e a)))) ≐
      monus one (eqb (polyRepeated p N e (monus N (e + e)) a b) (fullWord p N H)) := by
  change Γ ⊢[PRAAx] inst2 sqfInnerB b (pairT p (pairT N (pairT H (pairT e a)))) ≐
    monus one (eqb (polyRepeated p N e (monus N (e + e)) a b) (fullWordWrap p N H))
  ipra_eval [sqfInnerB, subst_polyRepeated, subst_fullWordWrap]

private def sqfMidB : PTm 2 :=
  let z := var 1
  let p := fstT z
  let r1 := sndT z
  let N := fstT r1
  let r2 := sndT r1
  let H := fstT r2
  let e := sndT r2
  let d := monus N (e + e)
  allB sqfInnerB (pw p d) (pairT p (pairT N (pairT H (pairT e (var 0)))))

private theorem sqfMidB_at (p N H e a : PTm n) :
    Γ ⊢[PRAAx] inst2 sqfMidB a (pairT p (pairT N (pairT H e))) ≐
      allB sqfInnerB (pw p (monus N (e + e))) (pairT p (pairT N (pairT H (pairT e a)))) := by
  ipra_eval [sqfMidB, allB]

private def sqfOuterB : PTm 2 :=
  let z := var 1
  let p := fstT z
  let N := fstT (sndT z)
  let H := sndT (sndT z)
  let e := var 0
  monus one e + monus (e + e) N +
    allB sqfMidB (pw p e) (pairT p (pairT N (pairT H e)))

private theorem sqfOuterB_at (p N H e : PTm n) :
    Γ ⊢[PRAAx] inst2 sqfOuterB e (pairT p (pairT N H)) ≐
      monus one e + monus (e + e) N +
        allB sqfMidB (pw p e) (pairT p (pairT N (pairT H e))) := by
  ipra_eval [sqfOuterB, allB]

/-- Primitive-recursive `{0, 1}` indicator of `polySquarefree p N H`. -/
def polySquarefreeBit (p N H : PTm n) : PTm n :=
  allB sqfOuterB (succ N) (pairT p (pairT N H))

ipra_subst polySquarefreeBit [allB, subst_ap2, subst_pairT, ConciseIPRA.PTm.subst_succ]

theorem polySquarefree_elim {p N H e a b : PTm n}
    (h : Γ ⊢[PRAAx] polySquarefree p N H)
    (he1 : Γ ⊢[PRAAx] le one e) (hee : Γ ⊢[PRAAx] le (e + e) N)
    (ha : Γ ⊢[PRAAx] lt a (pw p e)) (hb : Γ ⊢[PRAAx] lt b (pw p (monus N (e + e)))) :
    Γ ⊢[PRAAx] neg (polyRepeated p N e (monus N (e + e)) a b ≐ fullWord p N H) := by
  ipra_elims h at [e, a, b] with [he1, hee, ha, hb]
    using [polySquarefree, subst_polyRepeated, subst_fullWord, neg, pw, subst_ap2]

/-- Object-level `polySquarefree p N H` implies `polySquarefreeBit p N H ≐ one`. -/
theorem polySquarefreeBit_of_squarefree {p N H : PTm n}
    (h : Γ ⊢[PRAAx] polySquarefree p N H) :
    Γ ⊢[PRAAx] polySquarefreeBit p N H ≐ one := by
  unfold polySquarefreeBit
  refine all_intro sqfOuterB ?_
  ipra_enter [_heN] with [h] using [subst_polySquarefree, subst_pairT]
  ipra_scope e sh1 Δ1 shifting [p, N, H]
  have hout := sqfOuterB_at (Γ := Δ1) p' N' H' e
  ipra_cases (lt_or_le e one) as [he0, he1] with [h, hout]
  · have hz := le_antisymm (Order.le_of_lt_succ he0) (zero_le e)
    have hm1 := (congrMonus (.eqRefl one) hz).eqTrans (monus_zero one)
    refine .impI ?_
    have h0 := add_eq_zero_left (add_eq_zero_left (hout.wk.eqSymm.eqTrans Prf.hyp0))
    exact absurd_one_zero Fm.bot (hm1.wk.eqSymm.eqTrans h0)
  · ipra_cases (lt_or_le N' (e + e)) as [hgt, hee] with [h, hout, he1]
    · have hpos := Common.one_le_monus_of_lt N' (e + e) hgt
      refine .impI ?_
      have h0 := add_eq_zero_right (add_eq_zero_left (hout.wk.eqSymm.eqTrans Prf.hyp0))
      exact absurd_one_zero Fm.bot
        (le_antisymm (le_congr (.eqRefl one) h0 hpos.wk) (zero_le one))
    · have hmid1 : (le (e + e) N') :: (le one e) :: Δ1 ⊢[PRAAx]
          allB sqfMidB (pw p' e) (pairT p' (pairT N' (pairT H' e))) ≐ one := by
        dsimp only [Δ1]
        refine all_intro sqfMidB ?_
        ipra_enter [ha] with [h, he1, hee] using [subst_polySquarefree, subst_pairT, pw, subst_ap2]
        ipra_scope a sh2 Δ2 shifting [p', N', H', e]
        have hmid_at := sqfMidB_at (Γ := Δ2) p'' N'' H'' e' a
        have hin1 : Δ2 ⊢[PRAAx] allB sqfInnerB (pw p'' (monus N'' (e' + e')))
            (pairT p'' (pairT N'' (pairT H'' (pairT e' a)))) ≐ one := by
          dsimp only [Δ2]
          refine all_intro sqfInnerB ?_
          ipra_enter [hb] with [h, he1, hee, ha]
            using [subst_polySquarefree, subst_pairT, pw, subst_ap2, PTm.subst_monus, PTm.subst_add]
          ipra_scope b sh3 Δ3 shifting [p'', N'', H'', e', a]
          have hin_at := sqfInnerB_at (Γ := Δ3) p''' N''' H''' e'' a' b
          have hneq := polySquarefree_elim h he1 hee ha hb
          have hval1 : Δ3 ⊢[PRAAx] inst2 sqfInnerB b
              (pairT p''' (pairT N''' (pairT H''' (pairT e'' a')))) ≐ one :=
            hin_at.eqTrans ((congrMonus (.eqRefl one) (eqb_of_ne hneq)).eqTrans (monus_zero one))
          exact .impI (absurd_one_zero Fm.bot (hval1.wk.eqSymm.eqTrans Prf.hyp0))
        have hmid_val := hmid_at.eqTrans hin1
        exact .impI (absurd_one_zero Fm.bot (hmid_val.wk.eqSymm.eqTrans Prf.hyp0))
      refine .impI ?_
      have h0 := add_eq_zero_right (hout.wk.eqSymm.eqTrans Prf.hyp0)
      exact absurd_one_zero Fm.bot (hmid1.wk.eqSymm.eqTrans h0)

/-- `polySquarefreeBit p N H ≐ one` reflects back to object-level `polySquarefree p N H`. -/
theorem squarefree_of_polySquarefreeBit {p N H : PTm n}
    (h : Γ ⊢[PRAAx] polySquarefreeBit p N H ≐ one) :
    Γ ⊢[PRAAx] polySquarefree p N H := by
  unfold polySquarefree neg
  ipra_enter [he1, hee, ha, hb, heq] with [h]
    using [subst_polySquarefreeBit, subst_polyRepeated, subst_fullWord]
  let p3 : PTm (n + 1 + 1 + 1) := Syn.subst (fun i => var i.succ)
    (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) p))
  let N3 : PTm (n + 1 + 1 + 1) := Syn.subst (fun i => var i.succ)
    (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) N))
  let H3 : PTm (n + 1 + 1 + 1) := Syn.subst (fun i => var i.succ)
    (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) H))
  let e : PTm (n + 1 + 1 + 1) := var 2
  let a : PTm (n + 1 + 1 + 1) := var 1
  let b : PTm (n + 1 + 1 + 1) := var 0
  have he_lt := Order.lt_succ_of_le (le_trans (le_add_right e e) hee)
  have hout_ne := all_elim sqfOuterB h he_lt
  have hmask0 := (congrAdd he1 hee).eqTrans (add_zero zero)
  have hmid_eq := (sqfOuterB_at p3 N3 H3 e).eqTrans
    ((congrAdd hmask0 (.eqRefl _)).eqTrans (zero_add _))
  have hmid_ne := Prf.impI (hout_ne.wk.impE (hmid_eq.wk.eqTrans Prf.hyp0))
  have hmid1 := allB_eq_one_of_ne_zero sqfMidB (pw p3 e) (pairT p3 (pairT N3 (pairT H3 e))) hmid_ne
  have ha_ne := all_elim sqfMidB hmid1 ha
  have hin_ne := Prf.impI (ha_ne.wk.impE ((sqfMidB_at p3 N3 H3 e a).wk.eqTrans Prf.hyp0))
  have hin1 := allB_eq_one_of_ne_zero sqfInnerB (pw p3 (monus N3 (e + e)))
    (pairT p3 (pairT N3 (pairT H3 (pairT e a)))) hin_ne
  have hb_ne := all_elim sqfInnerB hin1 hb
  have hin_zero := (sqfInnerB_at p3 N3 H3 e a b).eqTrans
    ((congrMonus (.eqRefl one) (eqb_of_eq heq)).eqTrans (le_refl one))
  exact hb_ne.impE hin_zero

/-! ## Squarefreeness and coprimality of factors -/

private def factorEq (p N d e D E H : PTm n) : Fm PTm n :=
  pmul p (succ N) (fullWord p d D) (fullWord p e E) ≐ fullWord p N H

private theorem subst_factorEq {m : ℕ} (σ : Fin n → PTm m) (p N d e D E H : PTm n) :
    (factorEq p N d e D E H).subst σ =
      factorEq (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ d) (Syn.subst σ e)
        (Syn.subst σ D) (Syn.subst σ E) (Syn.subst σ H) := by
  simp only [factorEq, Fm.subst_eq, pmul, subst_four, subst_fullWord, ConciseIPRA.PTm.subst_succ]

/-- Any monic cofactor `(e, E)` of a squarefree monic polynomial `(N, H) = (d, D) · (e, E)`
is itself squarefree. -/
theorem squarefree_factor_right {p N H d e D E : PTm n}
    (hp2 : Γ ⊢[PRAAx] le two p)
    (hN : Γ ⊢[PRAAx] N ≐ d + e)
    (hD : Γ ⊢[PRAAx] lt D (pw p d))
    (hfact : Γ ⊢[PRAAx] pmul p (succ N) (fullWord p d D) (fullWord p e E) ≐ fullWord p N H)
    (hsqf : Γ ⊢[PRAAx] polySquarefree p N H) :
    Γ ⊢[PRAAx] polySquarefree p e E := by
  have hfact_w : Γ ⊢[PRAAx] factorEq p N d e D E H := hfact
  unfold polySquarefree neg
  ipra_enter [hk1, hkke, ha, hb, hrep] with [hp2, hN, hD, hfact_w, hsqf]
    using [subst_factorEq, subst_polySquarefree, subst_polyRepeated, subst_fullWord]
  let p3 : PTm (n + 1 + 1 + 1) := Syn.subst (fun i => var i.succ)
    (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) p))
  let N3 : PTm (n + 1 + 1 + 1) := Syn.subst (fun i => var i.succ)
    (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) N))
  let H3 : PTm (n + 1 + 1 + 1) := Syn.subst (fun i => var i.succ)
    (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) H))
  let d3 : PTm (n + 1 + 1 + 1) := Syn.subst (fun i => var i.succ)
    (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) d))
  let e3 : PTm (n + 1 + 1 + 1) := Syn.subst (fun i => var i.succ)
    (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) e))
  let D3 : PTm (n + 1 + 1 + 1) := Syn.subst (fun i => var i.succ)
    (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) D))
  let E3 : PTm (n + 1 + 1 + 1) := Syn.subst (fun i => var i.succ)
    (Syn.subst (fun i => var i.succ) (Syn.subst (fun i => var i.succ) E))
  let k : PTm (n + 1 + 1 + 1) := var 2
  let a : PTm (n + 1 + 1 + 1) := var 1
  let b : PTm (n + 1 + 1 + 1) := var 0
  let s := monus e3 (k + k)
  have hfact3 : _ ⊢[PRAAx] pmul p3 (succ N3) (fullWord p3 d3 D3) (fullWord p3 e3 E3) ≐
      fullWord p3 N3 H3 := hfact_w
  have hp3 := le_trans Common.one_le_two hp2
  have heN3 := le_congr (.eqRefl e3) hN.eqSymm (le_add_left e3 d3)
  have hsucc_eN := Order.succ_le_succ heN3
  let A := fullWord p3 k a
  have hA_lt := full_lt hp2 ha
  have hkk_e := Order.succ_le_succ hkke
  have hAA_N_lt := pmul_low_of_le_succ hp3 hA_lt hA_lt
    (le_succ_add_succ_self k k) (le_trans hkk_e hsucc_eN)
  have hAA_e_lt := lt_of_lt_of_le hAA_N_lt (pw_le_pw_exp hp3 hkk_e)
  have hAA_widen := pmul_widen p3 (succ e3) (succ N3) A A hp3 hsucc_eN hAA_e_lt
  have hs_eq := (eq_add_of_le hkke).eqSymm
  have hrep_sum := le_succ_add_succ hs_eq
  have hrep_N_lt := pmul_low_of_le_succ hp3 hAA_N_lt (full_lt hp2 hb) hrep_sum hsucc_eN
  have hrep_widen :=
    (four_congr mulProg (.eqRefl p3) (.eqRefl (succ e3)) hAA_widen (.eqRefl (fullWord p3 s b))).eqTrans
      (pmul_widen p3 (succ e3) (succ N3) (pmul p3 (succ N3) A A) (fullWord p3 s b) hp3 hsucc_eN hrep_N_lt)
  have hE_eq := hrep_widen.eqSymm.eqTrans hrep
  have hsumN := hN.eqTrans ((add_comm d3 e3).eqTrans
    ((congrAdd hs_eq.eqSymm (.eqRefl d3)).eqTrans (add_assoc (k + k) s d3)))
  have hsd_eq := (Common.monus_of_eq hsumN).eqSymm
  have hsd_le := Order.succ_le_succ (le_congr hsd_eq.eqSymm (.eqRefl N3) (Common.monus_le_self N3 (k + k)))
  have hmon := pmul_fullWord_monic hp2 hb hD hsd_le
  let c := rem (pmul p3 (succ N3) (fullWord p3 s b) (fullWord p3 d3 D3)) (pw p3 (s + d3))
  have hc_lt := lt_congr (.eqRefl c) (congrAp2 powF hsd_eq (.eqRefl p3)) hmon.andE₁
  have hcomb_eq := hmon.andE₂.eqTrans
    (congrAdd (.eqRefl c) (congrMul (.eqRefl one) (congrAp2 powF hsd_eq (.eqRefl p3))))
  have hH_rep :=
    (four_congr mulProg (.eqRefl p3) (.eqRefl (succ N3)) (.eqRefl (pmul p3 (succ N3) A A)) hcomb_eq.eqSymm).eqTrans
      ((pmul_assoc p3 (succ N3) (pmul p3 (succ N3) A A) (fullWord p3 s b) (fullWord p3 d3 D3) hp3).eqSymm.eqTrans
        ((four_congr mulProg (.eqRefl p3) (.eqRefl (succ N3)) hE_eq (.eqRefl (fullWord p3 d3 D3))).eqTrans
          ((pmul_comm p3 (succ N3) (fullWord p3 e3 E3) (fullWord p3 d3 D3) hp3).eqTrans hfact3)))
  have hkk_N := le_trans hkke heN3
  exact (polySquarefree_elim hsqf hk1 hkk_N ha hc_lt).impE hH_rep

/-- In a squarefree monic factorization `(N, H) = (d, D) · (e, E)` (`d ≥ 1`), the factor
`(d, D)` cannot divide `(e, E)`. -/
theorem squarefree_factor_coprime {p N H d e D E : PTm n}
    (hp2 : Γ ⊢[PRAAx] le two p) (hd1 : Γ ⊢[PRAAx] le one d)
    (hN : Γ ⊢[PRAAx] N ≐ d + e)
    (hD : Γ ⊢[PRAAx] lt D (pw p d)) (hE : Γ ⊢[PRAAx] lt E (pw p e))
    (hfact : Γ ⊢[PRAAx] pmul p (succ N) (fullWord p d D) (fullWord p e E) ≐ fullWord p N H)
    (hsqf : Γ ⊢[PRAAx] polySquarefree p N H) :
    Γ ⊢[PRAAx] neg (rmod p (succ N) d D (fullWord p e E) ≐ zero) := by
  have hp := le_trans Common.one_le_two hp2
  have hdN : Γ ⊢[PRAAx] le d N := le_congr (.eqRefl d) hN.eqSymm (le_add_right d e)
  have heN : Γ ⊢[PRAAx] le e N := le_congr (.eqRefl e) hN.eqSymm (le_add_left e d)
  have hd_sN : Γ ⊢[PRAAx] le d (succ N) := le_trans hdN (le_succ_self N)
  have he_sN : Γ ⊢[PRAAx] le (succ e) (succ N) := Order.succ_le_succ heN
  have hEf_sN : Γ ⊢[PRAAx] lt (fullWord p e E) (pw p (succ N)) :=
    lt_of_lt_of_le (full_lt hp2 hE) (pw_le_pw_exp hp he_sN)
  refine .impI ?_
  have hrem0 : (rmod p (succ N) d D (fullWord p e E) ≐ zero) :: Γ ⊢[PRAAx]
      rmod p (succ N) d D (fullWord p e E) ≐ zero := Prf.hyp0
  ipra_cases (lt_or_le e d) as [hlt, hde] with
    [hp2 := hp2.wk, hp := hp.wk, hd1 := hd1.wk, hN := hN.wk, hD := hD.wk, hE := hE.wk,
     hfact := hfact.wk, hsqf := hsqf.wk, hd_sN := hd_sN.wk, hEf_sN := hEf_sN.wk, hrem0]
  · have hEf_d := lt_of_lt_of_le (full_lt hp2 hE) (pw_le_pw_exp hp hlt)
    have hEf_zero := (rmod_low hp2 hD hd_sN hEf_d).eqSymm.eqTrans hrem0
    have hcoef := (full_top hp2 hE).eqSymm.eqTrans
      ((coef_congr (.eqRefl p) hEf_zero (.eqRefl e)).eqTrans (coef_zero_word hp e))
    exact absurd_one_zero Fm.bot hcoef
  · let s := monus e d
    have hds_e := (eq_add_of_le hde).eqSymm
    have hdd_N := le_congr (.eqRefl (d + d)) hN.eqSymm (Common.add_le_add (le_refl d) hde)
    have hN_split := hN.eqTrans ((congrAdd (.eqRefl d) hds_e.eqSymm).eqTrans (add_assoc d d s).eqSymm)
    have hs_eq := (Common.monus_of_eq hN_split).eqSymm
    let Q := qmod p (succ N) d D (fullWord p e E)
    have heq1 := (add_succ d s).eqTrans (congrSucc hds_e)
    have hds_sN := le_congr heq1.eqSymm (.eqRefl (succ N))
      (Order.succ_le_succ (le_congr (.eqRefl e) hN.eqSymm (le_add_left e d)))
    have hEf_ds := lt_congr (.eqRefl (fullWord p e E))
      (congrAp2 powF heq1.eqSymm (.eqRefl p)) (full_lt hp2 hE)
    have hQ_lt := qmod_small hp2 hD hd_sN hds_sN hEf_ds
    have hQD_eq :=
      ((padd_comm p (succ N) hp zero (pmul p (succ N) Q (fullWord p d D))).eqTrans
        (padd_zero_right p (succ N) hp (pmul_lt p (succ N) Q (fullWord p d D) hp))).eqSymm.eqTrans
        ((four_congr addProg (.eqRefl p) (.eqRefl (succ N)) hrem0.eqSymm
          (.eqRefl (pmul p (succ N) Q (fullWord p d D)))).eqTrans
          (msplit hp2 hD hd_sN (fullWord p e E) hEf_sN))
    have hsd_e := (add_comm s d).eqTrans hds_e
    have hsd_lt := lt_congr hsd_e.eqSymm (.eqRefl (succ N))
      (Order.lt_succ_of_le (le_congr (.eqRefl e) hN.eqSymm (le_add_left e d)))
    have htop_prod := pmul_monic_top hp2 hD hsd_lt (.allI (.impI (.impI
      (coef_high_zero (Order.shift_one_le hp).wk.wk (shift_lt_pw hQ_lt).wk.wk Prf.hyp1))))
    have hQ_top := htop_prod.eqSymm.eqTrans
      ((coef_congr (.eqRefl p) hQD_eq hsd_e).eqTrans (full_top hp2 hE))
    have hQ_monic := monic_of_top hp2 hQ_lt hQ_top
    let b := rem Q (pw p s)
    have hb_lt := lt_congr (.eqRefl b) (congrAp2 powF hs_eq (.eqRefl p)) (rem_pw_lt hp)
    have hQ_full := hQ_monic.eqTrans
      (congrAdd (.eqRefl b) (congrMul (.eqRefl one) (congrAp2 powF hs_eq (.eqRefl p))))
    have hE_prod := (pmul_comm p (succ N) (fullWord p d D) (fullWord p (monus N (d + d)) b) hp).eqTrans
      ((four_congr mulProg (.eqRefl p) (.eqRefl (succ N)) hQ_full.eqSymm
        (.eqRefl (fullWord p d D))).eqTrans hQD_eq)
    have hH_rep := (pmul_assoc p (succ N) (fullWord p d D) (fullWord p d D)
        (fullWord p (monus N (d + d)) b) hp).eqTrans
      ((four_congr mulProg (.eqRefl p) (.eqRefl (succ N)) (.eqRefl (fullWord p d D)) hE_prod).eqTrans hfact)
    exact (polySquarefree_elim hsqf hd1 hdd_N hD hb_lt).impE hH_rep

/-! ## Extracting an irreducible factor of minimum degree -/

private def dividesWrap (p d D N H : PTm n) : PTm n :=
  app PacketPolynomial.divides (five p d D N H)

private theorem subst_dividesWrap {m : ℕ} (σ : Fin n → PTm m) (p d D N H : PTm n) :
    Syn.subst σ (dividesWrap p d D N H) =
      dividesWrap (Syn.subst σ p) (Syn.subst σ d) (Syn.subst σ D) (Syn.subst σ N) (Syn.subst σ H) := by
  show Syn.subst σ (app PacketPolynomial.divides (five p d D N H)) =
    app PacketPolynomial.divides (five (Syn.subst σ p) (Syn.subst σ d) (Syn.subst σ D)
      (Syn.subst σ N) (Syn.subst σ H))
  rw [ConciseIPRA.PTm.subst_app]
  congr 1; funext i; rcases casesFive i with rfl | rfl | rfl | rfl | rfl <;> rfl

private def divWordTest : PTm 2 :=
  let z := var 1
  let p := fstT z
  let r1 := sndT z
  let d := fstT r1
  let r2 := sndT r1
  let N := fstT r2
  let H := sndT r2
  dividesWrap p d (var 0) N H

private theorem divWordTest_at (p d D N H : PTm n) :
    Γ ⊢[PRAAx] inst2 divWordTest D (pairT p (pairT d (pairT N H))) ≐
      app PacketPolynomial.divides (five p d D N H) := by
  change Γ ⊢[PRAAx] inst2 divWordTest D (pairT p (pairT d (pairT N H))) ≐ dividesWrap p d D N H
  ipra_eval [divWordTest, subst_dividesWrap]

private def divDegTest : PTm 2 :=
  let z := var 1
  let p := fstT z
  let N := fstT (sndT z)
  let H := sndT (sndT z)
  let d := succ (var 0)
  exB divWordTest (pw p d) (pairT p (pairT d (pairT N H)))

private theorem divDegTest_at (p N H t : PTm n) :
    Γ ⊢[PRAAx] inst2 divDegTest t (pairT p (pairT N H)) ≐
      exB divWordTest (pw p (succ t)) (pairT p (pairT (succ t) (pairT N H))) := by
  ipra_eval [divDegTest, exB, allB]

/-- Least proper divisor degree `1 ≤ d < N` of a reducible monic polynomial `(N, H)`. -/
def leastFactorDeg (p N H : PTm n) : PTm n :=
  succ (wit divDegTest (monus N one) (pairT p (pairT N H)))

/-- Lower word `D < p^d` of the least-degree monic factor of `(N, H)`. -/
def leastFactorWord (p N H : PTm n) : PTm n :=
  let d := leastFactorDeg p N H
  wit divWordTest (pw p d) (pairT p (pairT d (pairT N H)))

/-- Cofactor lower word `E < p^{N ∸ d}` of `(N, H)` divided by `(d, D)`. -/
def leastCofactorWord (p N H : PTm n) : PTm n :=
  quotWord (five p (leastFactorDeg p N H) (leastFactorWord p N H) N H)

/-- Every reducible monic polynomial `(N, H)` (`N ≥ 1`, `monicIrreducibleBit p N H ≐ zero`)
factors as `(N, H) = (d, D) · (e, E)` where `(d, D)` is irreducible (`WordField.valid p d D`)
and `1 ≤ d < N`, `1 ≤ e < N`, `N ≐ d + e`. -/
theorem least_irreducible_factor {p N H : PTm n}
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p))
    (hN1 : Γ ⊢[PRAAx] le one N) (hH : Γ ⊢[PRAAx] lt H (pw p N))
    (hred : Γ ⊢[PRAAx] monicIrreducibleBit p N H ≐ zero) :
    let d := leastFactorDeg p N H
    let D := leastFactorWord p N H
    let e := monus N d
    let E := leastCofactorWord p N H
    Γ ⊢[PRAAx] WordField.valid p d D ⋏ le one e ⋏ lt e N ⋏ (N ≐ d + e) ⋏ lt E (pw p e) ⋏
      (pmul p (succ N) (fullWord p d D) (fullWord p e E) ≐ fullWord p N H) := by
  intro d D e E
  have hp2 := (prime_of_test hpc).andE₁
  have hex1 : Γ ⊢[PRAAx] exB divDegTest (monus N one) (pairT p (pairT N H)) ≐ one := by
    ipra_cases (ex_cases divDegTest (monus N one) (pairT p (pairT N H))) as [hnone, hsome]
      with [hN1, hred]
    · have hirr1 : (exB divDegTest (monus N one) (pairT p (pairT N H)) ≐ zero) :: Γ ⊢[PRAAx]
          monicIrreducibleBit p N H ≐ one := by
        refine monic_irreducible_word_of_no_proper_divisor p N H hN1 ?_
        let Δ := lt (var 0) (Syn.shift (monus N one)) ::
          ((exB divDegTest (monus N one) (pairT p (pairT N H)) ≐ zero) :: Γ).map Fm.shift
        let p' := Syn.shift (Syn.shift p)
        let N' := Syn.shift (Syn.shift N)
        let H' := Syn.shift (Syn.shift H)
        let t' := Syn.shift (var 0 : PTm (n + 1))
        let Ξ := lt (var 0) (pw p' (t' + num 1)) :: Δ.map Fm.shift
        have hnone1 : Δ ⊢[PRAAx] (exB divDegTest (monus N one) (pairT p (pairT N H)) ≐ zero).shift :=
          hnone.shift.wk
        have hnone2 : Ξ ⊢[PRAAx] exB divDegTest (monus N' one) (pairT p' (pairT N' H')) ≐ zero := by
          have hs : Ξ ⊢[PRAAx] ((exB divDegTest (monus N one) (pairT p (pairT N H)) ≐ zero).shift).shift :=
            hnone1.shift.wk
          simpa only [Δ, Ξ, p', N', H', Fm.shift, Syn.shift, Fm.subst_eq, exB, allB,
            PTm.subst_monus, subst_ap2, subst_pairT, ConciseIPRA.PTm.subst_succ,
            ConciseIPRA.PTm.subst_zero] using hs
        have ht_lt : Ξ ⊢[PRAAx] lt t' (monus N' one) := by
          have ht0 : Δ ⊢[PRAAx] lt (var 0) (Syn.shift (monus N one)) := Prf.hyp0
          have hts : Ξ ⊢[PRAAx] (lt (var 0) (Syn.shift (monus N one))).shift := ht0.shift.wk
          simpa only [Ξ, t', N', Fm.shift, Syn.shift, subst_lt, PTm.subst_monus,
            ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using hts
        have hdeg0 := (divDegTest_at (Γ := Ξ) p' N' H' t').eqSymm.eqTrans
          (ex_none divDegTest hnone2 ht_lt)
        have hsucc_t : Ξ ⊢[PRAAx] t' + num 1 ≐ succ t' := (succ_eq_add_one t').eqSymm
        have hb_lt : Ξ ⊢[PRAAx] lt (var 0) (pw p' (succ t')) :=
          lt_congr (.eqRefl _) (congrAp2 powF hsucc_t (.eqRefl p')) Prf.hyp0
        have hw0 := (divWordTest_at (Γ := Ξ) p' (succ t') (var 0) N' H').eqSymm.eqTrans
          (ex_none divWordTest hdeg0 hb_lt)
        exact (congrApp PacketPolynomial.divides (fun i => by
          rcases casesFive i with rfl | rfl | rfl | rfl | rfl
          · exact .eqRefl p'
          · exact hsucc_t
          · exact .eqRefl (var 0)
          · exact .eqRefl N'
          · exact .eqRefl H')).eqTrans hw0
      exact absurd_one_zero _ (hirr1.eqSymm.eqTrans hred)
    · exact hsome
  let t₀ := wit divDegTest (monus N one) (pairT p (pairT N H))
  have ht₀ := ex_elim divDegTest hex1
  have ht₀_lt : Γ ⊢[PRAAx] lt t₀ (monus N one) := ht₀.andE₁
  have hd1 : Γ ⊢[PRAAx] le one d := Common.one_le_succ t₀
  have hd_lt_N : Γ ⊢[PRAAx] lt d N := by
    have hN_split : Γ ⊢[PRAAx] one + monus N one ≐ N := (eq_add_of_le hN1).eqSymm
    have h1 : Γ ⊢[PRAAx] le (one + succ t₀) N :=
      le_congr (.eqRefl _) hN_split (Common.add_le_add (le_refl one) ht₀_lt)
    have h2 : Γ ⊢[PRAAx] succ d ≐ one + succ t₀ := by
      dsimp only [d, leastFactorDeg]
      ipra_ring
    exact le_congr h2.eqSymm (.eqRefl N) h1
  have he1 : Γ ⊢[PRAAx] le one e := Common.one_le_monus_of_lt d N hd_lt_N
  have hN_eq : Γ ⊢[PRAAx] N ≐ d + e := eq_add_of_le (le_of_lt hd_lt_N)
  have he_lt_N : Γ ⊢[PRAAx] lt e N := by
    have h1 : Γ ⊢[PRAAx] le (one + e) (d + e) := Common.add_le_add hd1 (le_refl e)
    exact le_congr ((succ_eq_add_one e).eqTrans (add_comm e one)).eqSymm hN_eq.eqSymm h1
  have hword_ex1 : Γ ⊢[PRAAx] exB divWordTest (pw p d) (pairT p (pairT d (pairT N H))) ≐ one := by
    have hne : Γ ⊢[PRAAx] neg (exB divWordTest (pw p d) (pairT p (pairT d (pairT N H))) ≐ zero) :=
      .impI (ht₀.andE₂.wk.impE ((divDegTest_at p N H t₀).wk.eqTrans Prf.hyp0))
    ipra_cases (ex_cases divWordTest (pw p d) (pairT p (pairT d (pairT N H)))) as [hz, ho]
      with [hne]
    · exact .botE _ (hne.impE hz)
    · exact ho
  have hD_el := ex_elim divWordTest hword_ex1
  have hD : Γ ⊢[PRAAx] lt D (pw p d) := hD_el.andE₁
  have hdiv_ne : Γ ⊢[PRAAx] neg (app PacketPolynomial.divides (five p d D N H) ≐ zero) :=
    .impI (hD_el.andE₂.wk.impE ((divWordTest_at p d D N H).wk.eqTrans Prf.hyp0))
  have hdiv1 : Γ ⊢[PRAAx] app PacketPolynomial.divides (five p d D N H) ≐ one := by
    ipra_cases (zero_or_succ (app PacketPolynomial.divides (five p d D N H))) as [hz, hs]
      with [hdiv_ne]
    · exact .botE _ (hdiv_ne.impE hz)
    · exact le_antisymm (divides_le_one p d D N H) (le_congr (.eqRefl one) hs.eqSymm (Common.one_le_succ _))
  have hw := word_of_divides hp2 hD hH hdiv1
  have hE : Γ ⊢[PRAAx] lt E (pw p e) := hw.andE₂.andE₁
  have hfact : Γ ⊢[PRAAx] pmul p (succ N) (fullWord p d D) (fullWord p e E) ≐ fullWord p N H :=
    hw.andE₂.andE₂
  have hirrD : Γ ⊢[PRAAx] monicIrreducibleBit p d D ≐ one := by
    refine monic_irreducible_word_of_no_proper_divisor p d D hd1 ?_
    let Δ := lt (var 0) (Syn.shift (monus d one)) :: Γ.map Fm.shift
    let p' := Syn.shift (Syn.shift p)
    let N' := Syn.shift (Syn.shift N)
    let H' := Syn.shift (Syn.shift H)
    let d' := Syn.shift (Syn.shift d)
    let D' := Syn.shift (Syn.shift D)
    let e' := Syn.shift (Syn.shift e)
    let E' := Syn.shift (Syn.shift E)
    let t₀' := Syn.shift (Syn.shift t₀)
    let s := Syn.shift (var 0 : PTm (n + 1))
    let c := s + num 1
    let C := (var 0 : PTm (n + 1 + 1))
    let Ξ := lt C (pw p' c) :: Δ.map Fm.shift
    have hp2' : Ξ ⊢[PRAAx] le two p' := (shift_two_le (shift_two_le hp2).wk).wk
    have hp' := le_trans Common.one_le_two hp2'
    have hD' : Ξ ⊢[PRAAx] lt D' (pw p' d') := (shift_lt_pw (shift_lt_pw hD).wk).wk
    have hE' : Ξ ⊢[PRAAx] lt E' (pw p' e') := (shift_lt_pw (shift_lt_pw hE).wk).wk
    have hH' : Ξ ⊢[PRAAx] lt H' (pw p' N') := (shift_lt_pw (shift_lt_pw hH).wk).wk
    have hC' : Ξ ⊢[PRAAx] lt C (pw p' c) := Prf.hyp0
    have hd'_eq : Ξ ⊢[PRAAx] d' ≐ succ t₀' := .eqRefl _
    have hN'_eq : Ξ ⊢[PRAAx] N' ≐ d' + e' := by
      have h0 := Order.shift_eq hN_eq
      rw [shf_add] at h0
      have hs1 : Δ ⊢[PRAAx] Syn.shift N ≐ Syn.shift d + Syn.shift e := h0.wk
      have hs2 := Order.shift_eq hs1
      rw [shf_add] at hs2
      exact hs2.wk
    have hfact' : Ξ ⊢[PRAAx] pmul p' (succ N') (fullWord p' d' D') (fullWord p' e' E') ≐
        fullWord p' N' H' := by
      have h0 := Order.shift_eq hfact
      rw [shf_pmul, shift_succ'', shf_fullWord, shf_fullWord, shf_fullWord] at h0
      have hs1 : Δ ⊢[PRAAx] pmul (Syn.shift p) (succ (Syn.shift N))
          (fullWord (Syn.shift p) (Syn.shift d) (Syn.shift D))
          (fullWord (Syn.shift p) (Syn.shift e) (Syn.shift E)) ≐
          fullWord (Syn.shift p) (Syn.shift N) (Syn.shift H) := h0.wk
      have hs2 := Order.shift_eq hs1
      rw [shf_pmul, shift_succ'', shf_fullWord, shf_fullWord, shf_fullWord] at hs2
      exact hs2.wk
    have hs_lt_t₀ : Ξ ⊢[PRAAx] lt s t₀' := by
      have hs0 : Δ ⊢[PRAAx] lt (var 0) (Syn.shift (monus d one)) := Prf.hyp0
      have hss : Ξ ⊢[PRAAx] (lt (var 0) (Syn.shift (monus d one))).shift := hs0.shift.wk
      have hmon : Ξ ⊢[PRAAx] monus d' one ≐ t₀' :=
        (congrMonus hd'_eq (.eqRefl one)).eqTrans
          ((monus_succ (succ t₀') zero).eqTrans
            ((congrPred (monus_zero (succ t₀'))).eqTrans (pred_succ t₀')))
      have hlt_raw : Ξ ⊢[PRAAx] lt s (monus d' one) := by
        simpa only [Ξ, Δ, s, d', Fm.shift, Syn.shift, subst_lt, PTm.subst_monus,
          ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using hss
      exact lt_congr (.eqRefl s) hmon hlt_raw
    have ht₀'_def : t₀' = wit divDegTest (monus N' one) (pairT p' (pairT N' H')) := by
      simp only [t₀', t₀, p', N', H', Syn.shift, wit, Search.mu, subst_ap2, PTm.subst_monus,
        subst_pairT, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
    have hleast : Ξ ⊢[PRAAx] inst2 divDegTest s (pairT p' (pairT N' H')) ≐ zero := by
      rw [ht₀'_def] at hs_lt_t₀
      exact ex_least divDegTest hs_lt_t₀
    ipra_cases (zero_or_succ (app PacketPolynomial.divides (five p' c C d' D'))) as [hz, hpos]
      with [hp2', hp', hD', hE', hH', hC', hN'_eq, hfact', hleast]
    · exact hz
    · have hdiv_cD := le_antisymm (divides_le_one p' c C d' D')
        (le_congr (.eqRefl one) hpos.eqSymm (Common.one_le_succ _))
      have hwc := word_of_divides hp2' hC' hD' hdiv_cD
      let q₀ := quotWord (five p' c C d' D')
      have hcd := hwc.andE₁
      have hq₀ := hwc.andE₂.andE₁
      have hdN' := le_congr (.eqRefl d') hN'_eq.eqSymm (le_add_right d' e')
      have hsucc_dN := Order.succ_le_succ hdN'
      have hc_eq_d := (eq_add_of_le hcd).eqSymm
      have hsum_c := le_succ_add_succ hc_eq_d
      have hprod_c_lt :=
        pmul_low_of_le_succ hp' (full_lt hp2' hC') (full_lt hp2' hq₀) hsum_c hsucc_dN
      have hD_fact :=
        (pmul_widen p' (succ d') (succ N') (fullWord p' c C) (fullWord p' (monus d' c) q₀)
          hp' hsucc_dN hprod_c_lt).eqSymm.eqTrans hwc.andE₂.andE₂
      have hN_c := hN'_eq.eqTrans ((congrAdd hc_eq_d.eqSymm (.eqRefl e')).eqTrans (add_assoc c _ e'))
      have hm_eq := (Common.monus_of_eq hN_c).eqSymm
      have hm_le := Order.succ_le_succ (le_congr hm_eq.eqSymm (.eqRefl N') (Common.monus_le_self N' c))
      have hmon := pmul_fullWord_monic hp2' hq₀ hE' hm_le
      let q₁ := rem (pmul p' (succ N') (fullWord p' (monus d' c) q₀) (fullWord p' e' E'))
        (pw p' (monus d' c + e'))
      have hq₁_lt := lt_congr (.eqRefl q₁) (congrAp2 powF hm_eq (.eqRefl p')) hmon.andE₁
      have hq₁_full := hmon.andE₂.eqTrans (congrAdd (.eqRefl q₁)
        (congrMul (.eqRefl one) (congrAp2 powF hm_eq (.eqRefl p'))))
      have hH_fact :=
        (four_congr mulProg (.eqRefl p') (.eqRefl (succ N')) (.eqRefl (fullWord p' c C))
          hq₁_full.eqSymm).eqTrans
          ((pmul_assoc p' (succ N') (fullWord p' c C) (fullWord p' (monus d' c) q₀)
            (fullWord p' e' E') hp').eqSymm.eqTrans
            ((four_congr mulProg (.eqRefl p') (.eqRefl (succ N')) hD_fact
              (.eqRefl (fullWord p' e' E'))).eqTrans hfact'))
      have hcN' := le_trans hcd hdN'
      have hdiv_cN := divides_of_word hp2' hC' hq₁_lt hH' hcN' (le_refl (succ N')) hH_fact
      have hC_succ := lt_congr (.eqRefl C) (congrAp2 powF (succ_eq_add_one s).eqSymm (.eqRefl p')) hC'
      have hdiv_sN :=
        (congrApp PacketPolynomial.divides (ts := five p' (succ s) C N' H') (us := five p' c C N' H')
          (fun i => by
            rcases casesFive i with rfl | rfl | rfl | rfl | rfl
            · exact .eqRefl p'
            · exact succ_eq_add_one s
            · exact .eqRefl C
            · exact .eqRefl N'
            · exact .eqRefl H')).eqTrans hdiv_cN
      have hw_val := (divWordTest_at p' (succ s) C N' H').eqTrans hdiv_sN
      have hex_s := (divDegTest_at p' N' H' s).eqTrans
        (ex_intro divWordTest (.impI (absurd_one_zero Fm.bot
          (hw_val.wk.eqSymm.eqTrans Prf.hyp0))) hC_succ)
      exact absurd_one_zero _ (hex_s.eqSymm.eqTrans hleast)
  have hvalidD : Γ ⊢[PRAAx] WordField.valid p d D :=
    .andI hpc (.andI hd1 (.andI hD hirrD))
  exact .andI hvalidD (.andI he1 (.andI he_lt_N (.andI hN_eq (.andI hE hfact))))

/-! ## Strong induction over degree for `units p N H ∣ qFactorial p N` -/

private def sqfDvdBody : PTm 2 :=
  let p := fstT (var 1)
  let m := sndT (var 1)
  let H := var 0
  monus one (polySquarefreeBit p m H) +
    eqb (rem (qFactorial p m) (units p m H)) zero

private theorem sqfDvdBody_at (p m H : PTm n) :
    Γ ⊢[PRAAx] inst2 sqfDvdBody H (pairT p m) ≐
      monus one (polySquarefreeBit p m H) +
        eqb (rem (qFactorial p m) (units p m H)) zero := by
  ipra_eval [sqfDvdBody, subst_polySquarefreeBit, subst_qFactorial, subst_units]

private def degDvdBody : PTm 2 :=
  let p := var 1
  let m := var 0
  monus one m + eqb (allB sqfDvdBody (pw p m) (pairT p m)) one

private theorem degDvdBody_at (p m : PTm n) :
    Γ ⊢[PRAAx] inst2 degDvdBody m p ≐
      monus one m + eqb (allB sqfDvdBody (pw p m) (pairT p m)) one := by
  ipra_eval [degDvdBody, allB]

private theorem degDvd_step {p m : PTm n}
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p))
    (ih : Γ ⊢[PRAAx] allB degDvdBody m p ≐ one) :
    Γ ⊢[PRAAx] allB degDvdBody (succ m) p ≐ one := by
  have hp2 := (prime_of_test hpc).andE₁
  have hp := le_trans Common.one_le_two hp2
  have hcur : Γ ⊢[PRAAx] neg (inst2 degDvdBody m p ≐ zero) := by
    refine guarded_eqb_nonzero (degDvdBody_at p m) (.impI ?_)
    have hm1 : (le one m) :: Γ ⊢[PRAAx] le one m := Prf.hyp0
    refine all_intro sqfDvdBody ?_
    ipra_enter [hH] with [hpc := hpc.wk, hp2 := hp2.wk, hp := hp.wk, ih := ih.wk, hm1]
      using [subst_ap1, allB, subst_ap2, subst_pairT, pw]
    ipra_scope H sh Δ shifting [p, m]
    refine guarded_eqb_nonzero (sqfDvdBody_at p' m' H) (.impI ?_)
    have hbit_ge1 : (le one (polySquarefreeBit p' m' H)) :: Δ ⊢[PRAAx]
        le one (polySquarefreeBit p' m' H) := Prf.hyp0
    have hbit1 : (le one (polySquarefreeBit p' m' H)) :: Δ ⊢[PRAAx]
        polySquarefreeBit p' m' H ≐ one := by
      ipra_cases (all_cases sqfOuterB (succ m') (pairT p' (pairT m' H))) as [hz, ho]
        with [hbit_ge1]
      · exact absurd_one_zero _
          (le_antisymm (le_congr (.eqRefl one) hz hbit_ge1) (zero_le one))
      · exact ho
    have hsqf := squarefree_of_polySquarefreeBit hbit1
    ipra_cases (zero_or_succ (monicIrreducibleBit p' m' H)) as [hred, hirr_pos]
      with [hpc := hpc.wk, hp2 := hp2.wk, hp := hp.wk, ih := ih.wk, hm1 := hm1.wk,
            hH := hH.wk, hsqf]
    · have hlf := least_irreducible_factor hpc hm1 hH hred
      let d := leastFactorDeg p' m' H
      let D := leastFactorWord p' m' H
      let e := monus m' d
      let E := leastCofactorWord p' m' H
      have hvalidD := hlf.andE₁
      have hd1 := hvalidD.andE₂.andE₁
      have hD := hvalidD.andE₂.andE₂.andE₁
      have he1 := hlf.andE₂.andE₁
      have he_lt := hlf.andE₂.andE₂.andE₁
      have hm_eq := hlf.andE₂.andE₂.andE₂.andE₁
      have hE := hlf.andE₂.andE₂.andE₂.andE₂.andE₁
      have hfact := hlf.andE₂.andE₂.andE₂.andE₂.andE₂
      have hcop := squarefree_factor_coprime hp2 hd1 hm_eq hD hE hfact hsqf
      have hunits_split := units_irreducible_factor hvalidD he1 hm_eq hE hH hfact hcop
      have hsqf_e := squarefree_factor_right hp2 hm_eq hD hfact hsqf
      have hsqf_e_bit := polySquarefreeBit_of_squarefree hsqf_e
      have hall_e := guarded_eqb_read (degDvdBody_at p' e) he1 (all_elim degDvdBody ih he_lt)
      have hdvd_e := guarded_eqb_read (sqfDvdBody_at p' e E)
        ((congrMonus (.eqRefl one) hsqf_e_bit).eqTrans (le_refl one))
        (all_elim sqfDvdBody hall_e hE)
      have hunits_e_pos := Common.pos_of_one_le
        (unit_bounds p' e E (.andI hp2 (.andI he1 hE))).andE₁
      have hqF_e := eq_of_dvd' hunits_e_pos hdvd_e
      have hqF_d := qFactorial_last (Q := p') hd1
      have hadd := (qFactorial_congr (.eqRefl p') hm_eq).eqTrans (qBinom_add_mul hp d e).eqSymm
      have hreassoc : (monicIrreducibleBit p' m' H ≐ zero) :: (le one (polySquarefreeBit p' m' H)) :: Δ ⊢[PRAAx]
          (qFactorial p' (pred d) * monus (pw p' d) one) *
            (units p' e E * quo (qFactorial p' e) (units p' e E)) * qBinom p' (d + e) d ≐
          (monus (pw p' d) one * units p' e E) *
            (qFactorial p' (pred d) * quo (qFactorial p' e) (units p' e E) *
              qBinom p' (d + e) d) := by
        ipra_ring
      have hqF_m := hadd.eqTrans
        ((congrMul (congrMul hqF_d hqF_e) (.eqRefl (qBinom p' (d + e) d))).eqTrans
          (hreassoc.eqTrans (congrMul hunits_split.eqSymm (.eqRefl _))))
      have hunits_m_pos := Common.pos_of_one_le
        (unit_bounds p' m' H (.andI hp2 (.andI hm1 hH))).andE₁
      exact dvd_of_eq_mul_local hunits_m_pos hqF_m
    · have hirr1 := le_antisymm (monic_irreducible_bit_le p' m' H)
        (le_congr (.eqRefl one) hirr_pos.eqSymm (Common.one_le_succ _))
      have hvalid := Prf.andI hpc (.andI hm1 (.andI hH hirr1))
      have hunits := field_units hvalid
      have hqF := (qFactorial_last (Q := p') hm1).eqTrans
        ((mul_comm _ _).eqTrans (congrMul hunits.eqSymm (.eqRefl _)))
      have hunits_pos := Common.pos_of_one_le
        (unit_bounds p' m' H (.andI hp2 (.andI hm1 hH))).andE₁
      exact dvd_of_eq_mul_local hunits_pos hqF
  exact (allB_succ degDvdBody m p).eqTrans
    ((congrMul ih (sg_of_ne hcur)).eqTrans (one_mul one))

private theorem degDvd_all {p : PTm n} (M : PTm n)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) :
    Γ ⊢[PRAAx] allB degDvdBody M p ≐ one := by
  ipra_induct M using [allB, subst_ap2]
  · exact allB_zero degDvdBody p
  · ipra_step [ih] with [hpc] using [allB, subst_ap2, subst_ap1]
    exact degDvd_step hpc ih

/-- For any prime `p` (`le one (ap1 primeCode p)`) and any squarefree monic polynomial
`(N, H)` of positive degree `N ≥ 1` (`H < p^N`, `polySquarefree p N H`), the quotient unit
count `QuotientUnits.units p N H` divides `GaussianBinomial.qFactorial p N`. -/
theorem squarefree_units_dvd_qFactorial {p N H : PTm n}
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p))
    (hN1 : Γ ⊢[PRAAx] le one N) (hH : Γ ⊢[PRAAx] lt H (pw p N))
    (hsqf : Γ ⊢[PRAAx] polySquarefree p N H) :
    Γ ⊢[PRAAx] dvd (units p N H) (qFactorial p N) := by
  have hall_M := degDvd_all (succ N) hpc
  have hall_N : Γ ⊢[PRAAx] allB sqfDvdBody (pw p N) (pairT p N) ≐ one :=
    guarded_eqb_read (degDvdBody_at p N) hN1 (all_elim degDvdBody hall_M (le_refl (succ N)))
  have hbit1 := polySquarefreeBit_of_squarefree hsqf
  exact guarded_eqb_read (sqfDvdBody_at p N H)
    ((congrMonus (.eqRefl one) hbit1).eqTrans (le_refl one))
    (all_elim sqfDvdBody hall_N hH)

/-- Explicit integer quotient equation for `qFactorial p N` divided by `units p N H` on
any squarefree monic polynomial `(N, H)` of degree `N ≥ 1`. -/
theorem squarefree_units_mul_quo {p N H : PTm n}
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p))
    (hN1 : Γ ⊢[PRAAx] le one N) (hH : Γ ⊢[PRAAx] lt H (pw p N))
    (hsqf : Γ ⊢[PRAAx] polySquarefree p N H) :
    Γ ⊢[PRAAx] qFactorial p N ≐ units p N H * quo (qFactorial p N) (units p N H) := by
  have hp2 := (prime_of_test hpc).andE₁
  have hunits_pos := Common.pos_of_one_le
    (unit_bounds p N H (.andI hp2 (.andI hN1 hH))).andE₁
  exact eq_of_dvd' hunits_pos (squarefree_units_dvd_qFactorial hpc hN1 hH hsqf)

/-! ## Multi-place (`s`-tuple) product divisibility into `pw (qFactorial p N) s` -/

/-- Body for `∏_{i < s} units p N (W(i, x))` with parameter `⟨⟨p, N⟩, x⟩`. -/
def tupleUnitsBody (W : PTm 2) : PTm 2 :=
  let pN := fstT (var 1)
  units (fstT pN) (sndT pN) (inst2 W (var 0) (sndT (var 1)))

/-- Body for `∏_{i < s} quo (qFactorial p N) (units p N (W(i, x)))` with parameter `⟨⟨p, N⟩, x⟩`. -/
def tupleQuoBody (W : PTm 2) : PTm 2 :=
  let pN := fstT (var 1)
  let p := fstT pN
  let N := sndT pN
  quo (qFactorial p N) (units p N (inst2 W (var 0) (sndT (var 1))))

private theorem units_congr_word {p N a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] units p N a ≐ units p N b := by
  unfold units QuotientUnits.parameters LeanProofs.IPRA.Foundations.FilteredEnumeration.rank
  exact congrAp2 _ (.eqRefl (pw p N))
    (congrPairT (.eqRefl p) (congrPairT (.eqRefl N) h))

theorem tupleUnitsBody_at (W : PTm 2) (p N x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (tupleUnitsBody W) i (pairT (pairT p N) x) ≐
      units p N (inst2 W i x) := by
  refine Prf.eqTrans ?_ (units_congr_word (congrInst2 W (.eqRefl i) (snd_pair (pairT p N) x)))
  show Γ ⊢[PRAAx] inst2 (tupleUnitsBody W) i (pairT (pairT p N) x) ≐
    units p N (Syn.subst ![i, sndT (pairT (pairT p N) x)] W)
  ipra_eval [tupleUnitsBody, subst_units]

theorem tupleQuoBody_at (W : PTm 2) (p N x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (tupleQuoBody W) i (pairT (pairT p N) x) ≐
      quo (qFactorial p N) (units p N (inst2 W i x)) := by
  refine Prf.eqTrans ?_
    (congrAp2 quoF (.eqRefl (qFactorial p N))
      (units_congr_word (congrInst2 W (.eqRefl i) (snd_pair (pairT p N) x))))
  show Γ ⊢[PRAAx] inst2 (tupleQuoBody W) i (pairT (pairT p N) x) ≐
    quo (qFactorial p N) (units p N (Syn.subst ![i, sndT (pairT (pairT p N) x)] W))
  ipra_eval [tupleQuoBody, subst_qFactorial, subst_units]

/-- For any `s`-indexed family `W(i, x)` of squarefree monic polynomials `< p^N` (`N ≥ 1`),
`pw (qFactorial p N) s` factors exactly into the product of `units p N (W(i, x))` times the
product of integer degree quotients `quo (qFactorial p N) (units p N (W(i, x)))`. -/
theorem squarefree_tuple_units_mul_quo (W : PTm 2) {p N s x : PTm n}
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p))
    (hN1 : Γ ⊢[PRAAx] le one N)
    (hW : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift s) ⟶
      lt (inst2 W (var 0) (Syn.shift x)) (pw (Syn.shift p) (Syn.shift N)) ⋏
        polySquarefree (Syn.shift p) (Syn.shift N) (inst2 W (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] pw (qFactorial p N) s ≐
      ap2 (prodF (tupleUnitsBody W)) s (pairT (pairT p N) x) *
        ap2 (prodF (tupleQuoBody W)) s (pairT (pairT p N) x) := by
  ipra_induct_upto s using [pw, subst_ap2, subst_qFactorial, subst_pairT]
  · refine (pw_zero _).eqTrans ?_
    exact ((congrMul (prod_zero _ _) (prod_zero _ _)).eqTrans (one_mul one)).eqSymm
  · ipra_step [ih, hj] with [hpc, hN1]
      using [pw, subst_ap2, subst_ap1, subst_qFactorial, subst_pairT]
    ipra_scope j sh Δ shifting [p, N, x]
    have hWj := hW.allOpen.wk.wk.impE hj
    have hmul : Δ ⊢[PRAAx] qFactorial p' N' ≐
        units p' N' (inst2 W j x') * quo (qFactorial p' N') (units p' N' (inst2 W j x')) :=
      squarefree_units_mul_quo hpc hN1 hWj.andE₁ hWj.andE₂
    have hL : Δ ⊢[PRAAx] pw (qFactorial p' N') (succ j) ≐
        (ap2 (prodF (tupleUnitsBody W)) j (pairT (pairT p' N') x') *
          ap2 (prodF (tupleQuoBody W)) j (pairT (pairT p' N') x')) *
        (units p' N' (inst2 W j x') * quo (qFactorial p' N') (units p' N' (inst2 W j x'))) :=
      (pw_succ (qFactorial p' N') j).eqTrans (congrMul ih hmul)
    have hU : Δ ⊢[PRAAx] ap2 (prodF (tupleUnitsBody W)) (succ j) (pairT (pairT p' N') x') ≐
        ap2 (prodF (tupleUnitsBody W)) j (pairT (pairT p' N') x') * units p' N' (inst2 W j x') :=
      (prod_succ (tupleUnitsBody W) j (pairT (pairT p' N') x')).eqTrans
        (congrMul (.eqRefl _) (tupleUnitsBody_at W p' N' x' j))
    have hQ : Δ ⊢[PRAAx] ap2 (prodF (tupleQuoBody W)) (succ j) (pairT (pairT p' N') x') ≐
        ap2 (prodF (tupleQuoBody W)) j (pairT (pairT p' N') x') *
          quo (qFactorial p' N') (units p' N' (inst2 W j x')) :=
      (prod_succ (tupleQuoBody W) j (pairT (pairT p' N') x')).eqTrans
        (congrMul (.eqRefl _) (tupleQuoBody_at W p' N' x' j))
    refine hL.eqTrans (.eqTrans ?_ (congrMul hU hQ).eqSymm)
    ipra_ring

#print axioms pmul_fullWord_monic
#print axioms polySquarefree_elim
#print axioms polySquarefreeBit_of_squarefree
#print axioms squarefree_of_polySquarefreeBit
#print axioms squarefree_factor_right
#print axioms squarefree_factor_coprime
#print axioms least_irreducible_factor
#print axioms squarefree_units_dvd_qFactorial
#print axioms squarefree_units_mul_quo
#print axioms tupleUnitsBody_at
#print axioms tupleQuoBody_at
#print axioms squarefree_tuple_units_mul_quo

end LeanProofs.IPRA.Algebra.PolynomialWords.SquarefreeUnits
