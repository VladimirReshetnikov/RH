import IPRADerivations.Algebra.FiniteSeries.TowerFourierWordRead
import IPRADerivations.Foundations.KroneckerLetters
import IPRADerivations.Foundations.KroneckerCoordinates
import IPRADerivations.Algebra.FiniteSeries.MonomialUnit
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.PhiTwo
import IPRADerivations.Algebra.FiniteAlgebra.Monic.BasisProjection

/-! # Packed First-Block Word Addresses, Scalar Symmetry, and Cyclotomic Asymmetry

Establishes the generic Kronecker first-block address theory and distinguishes
the scalar-row Frobenius pairing from the cyclotomic tower pairing, with zero
`GRH` file imports:

1. **Section 1 (First-Block Word Addresses & Ordered-Pair Injectivity)**:
   Defines `firstBlockWord` (`letterIndex d u v k`) and `firstBlockAddress`
   (`wordIndex d L (firstBlockWord d u v k) (succ k)`), proves word validity
   and bound (`first_block_word_valid`, `first_block_address_lt`), exact digit
   decoding (`first_block_word_digit`), and ordered-pair injectivity for `2 ≤ k`
   (`first_block_address_injective`).
2. **Section 2 (Word Variables, Exact First-Block Entries, & Scalar Symmetry)**:
   Constructs `wordVarTable`, proves `word_var_pair_product`, expresses
   `formPairing` on `wordVarTable` as a double sum of `firstBlockAddress`
   monomials (`form_pairing_word_vars`, `form_pairing_first_block_entry`), and
   derives symmetry in `(u, v)` whenever Frobenius fixes the matrix columns
   (`fixed_frobenius_gram_symmetric`, `scalar_frobenius_gram_symmetric`,
   `scalar_form_pairing_first_block_symmetric`).
3. **Section 3 (Non-Zero Unit, Cyclotomic First-Block Asymmetry & `p=3, H=5` Witness)**:
   Proves `coeff_unit_ne_zero`, the two-step negative-power route formula
   (`negative_power_route_square_residue`), non-involution when `p^(2e) ≢ 1 (mod H)`
   (`negative_power_route_not_involution`), exact unit/zero entries and asymmetry
   of the cyclotomic tower pairing (`tower_fourier_first_block_entry`,
   `fourier_first_block_asymmetry`, `fourier_first_block_not_scalar`), and the
   explicit `p = 3, H = 5, d = 4` witness (`prime_five`, `phi_five`,
   `four_site_asymmetry_p3_H5`, `four_site_not_scalar_p3_H5`).
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.KroneckerDegrees
open LeanProofs.IPRA.Foundations.KroneckerEncoding
  (pointPowers subst_pointPowers point_powers_at point_degree point_exponent digit_of_add)
open private exponentBody exponent_body_at from IPRADerivations.Foundations.KroneckerSubstitution
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingKronecker
  (substitutedExponent totalDegree)
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (basis_at)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
  (generatorRelation generator_relation_lt)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime lpf lpf_dvd lpf_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (prime_congr two_le_lpf)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_eq')
open LeanProofs.IPRA.AnalyticNumberTheory.ReducedResidues
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (negativePower)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiTwo (three four prime_three le4_cases)
open LeanProofs.IPRA.AnalyticNumberTheory.Radical (phi_prime)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (gauss eq_of_dvd')
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_eq_of_eq dvd_of_rem_eq)

section FirstBlockWords

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Kronecker exponent encoding the monomial `z_u^k · z_v` in radix `succ d`. -/
def firstBlockWord (d u v k : PTm n) := letterIndex d u v k
ipra_subst firstBlockWord [subst_letterIndex]

/-- Packed address of `z_u^k · z_v` inside the total-degree-`k + 1` block. -/
def firstBlockAddress (d L u v k : PTm n) :=
  wordIndex d L (firstBlockWord d u v k) (succ k)
ipra_subst firstBlockAddress [subst_wordIndex, subst_firstBlockWord]

theorem first_block_word_valid (d L u v k : PTm n)
    (hu : Γ ⊢[PRAAx] lt u L) (hv : Γ ⊢[PRAAx] lt v L)
    (room : Γ ⊢[PRAAx] le (succ k) d) :
    Γ ⊢[PRAAx] word d L (firstBlockWord d u v k) (succ k) :=
  letter_degree d L u v k hu hv room

theorem first_block_address_lt (d L u v k : PTm n)
    (hu : Γ ⊢[PRAAx] lt u L) (hv : Γ ⊢[PRAAx] lt v L)
    (room : Γ ⊢[PRAAx] le (succ k) d) :
    Γ ⊢[PRAAx] lt (firstBlockAddress d L u v k) (wordLength d L) :=
  word_index_lt d L (firstBlockWord d u v k) (succ k)
    (first_block_word_valid d L u v k hu hv room) room

private theorem point_powers_exponent (b L u k : PTm n) (hu : Γ ⊢[PRAAx] lt u L) :
    Γ ⊢[PRAAx] substitutedExponent (pointPowers L u k) b L ≐ k * pw b u := by
  refine Prf.eqTrans ?_ (congrMul (.eqRefl k) (point_exponent b L u hu))
  unfold substitutedExponent
  refine sum_scale_bounded exponentBody exponentBody L k (pairT b (pointPowers L u one))
    (pairT b (pointPowers L u k)) ?_
  ipra_enter [hj] using [subst_pairT, subst_pointPowers, pw]
  ipra_scope j sh Δ shifting [b, L, u, k]
  refine (exponent_body_at (pointPowers L' u' k') b' j).eqTrans
    ((congrMul (point_powers_at L' u' k' j hj) (.eqRefl _)).eqTrans ?_)
  refine Prf.eqSymm ((congrMul (.eqRefl k')
    ((exponent_body_at (pointPowers L' u' one) b' j).eqTrans
      (congrMul (point_powers_at L' u' one j hj) (.eqRefl _)))).eqTrans ?_)
  ipra_ring

/-- Every multiplicity digit of `z_u^k · z_v` at coordinate `j < L` equals `[u = j] * k + [v = j]`. -/
theorem first_block_word_digit (d L u v k j : PTm n)
    (hu : Γ ⊢[PRAAx] lt u L) (hv : Γ ⊢[PRAAx] lt v L)
    (room : Γ ⊢[PRAAx] le (succ k) d) (hj : Γ ⊢[PRAAx] lt j L) :
    Γ ⊢[PRAAx] entry (decode (succ d) (firstBlockWord d u v k) L) j ≐ eqb u j * k + eqb v j := by
  have hkd : Γ ⊢[PRAAx] le k d := le_trans (le_succ_self k) room
  have w0 : Γ ⊢[PRAAx] word d L (k * pw (succ d) u) k :=
    letter_power_degree d L u k hu hkd
  have hstep := digit_of_add d L (k * pw (succ d) u) (firstBlockWord d u v k) v k j w0 room hv (.eqRefl _) hj
  have hdeg : Γ ⊢[PRAAx] le (totalDegree (pointPowers L u k) L) d :=
    le_congr (point_degree L u k hu).eqSymm (.eqRefl _) hkd
  have hexp : Γ ⊢[PRAAx] substitutedExponent (pointPowers L u k) (succ d) L ≐ k * pw (succ d) u :=
    point_powers_exponent (succ d) L u k hu
  have hdec : Γ ⊢[PRAAx] entry (decode (succ d) (k * pw (succ d) u) L) j ≐
      entry (decode (succ d) (substitutedExponent (pointPowers L u k) (succ d) L) L) j := by
    ipra_rw [hexp] using [subst_entry, subst_decode]
  have hleft : Γ ⊢[PRAAx] entry (decode (succ d) (k * pw (succ d) u) L) j ≐ eqb u j * k :=
    hdec.eqTrans ((word_digit (pointPowers L u k) d L j hdeg hj).eqTrans (point_powers_at L u k j hj))
  exact hstep.eqTrans (congrAdd hleft (.eqRefl _))

/-- Ordered-pair injectivity of `firstBlockAddress` whenever `2 ≤ k` and `succ k ≤ d`. -/
theorem first_block_address_injective (d L u v u' v' k : PTm n)
    (hk : Γ ⊢[PRAAx] le two k) (room : Γ ⊢[PRAAx] le (succ k) d)
    (hu : Γ ⊢[PRAAx] lt u L) (hv : Γ ⊢[PRAAx] lt v L)
    (hu' : Γ ⊢[PRAAx] lt u' L) (hv' : Γ ⊢[PRAAx] lt v' L)
    (same : Γ ⊢[PRAAx] firstBlockAddress d L u v k ≐ firstBlockAddress d L u' v' k) :
    Γ ⊢[PRAAx] (u ≐ u') ⋏ (v ≐ v') := by
  have wf := first_block_word_valid d L u v k hu hv room
  have wf' := first_block_word_valid d L u' v' k hu' hv' room
  have hw : Γ ⊢[PRAAx] firstBlockWord d u v k ≐ firstBlockWord d u' v' k :=
    (word_index_unique d L (firstBlockWord d u v k) (firstBlockWord d u' v' k)
      (succ k) (succ k) wf wf' room room same).andE₂
  have hdec : ∀ (a : PTm n) (ha : Γ ⊢[PRAAx] lt a L),
      Γ ⊢[PRAAx] eqb u a * k + eqb v a ≐ eqb u' a * k + eqb v' a := by
    intro a ha
    have hsw : Γ ⊢[PRAAx] entry (decode (succ d) (firstBlockWord d u v k) L) a ≐
        entry (decode (succ d) (firstBlockWord d u' v' k) L) a := by
      ipra_rw [hw] using [subst_entry, subst_decode]
    exact (first_block_word_digit d L u v k a hu hv room ha).eqSymm.eqTrans
      (hsw.eqTrans (first_block_word_digit d L u' v' k a hu' hv' room ha))
  have d_u := hdec u hu
  have hu_eq : Γ ⊢[PRAAx] u ≐ u' := by
    refine .orE (eq_or_ne u' u) (.eqSymm Prf.hyp0) ?_
    have rhs_zero : (neg (u' ≐ u) :: Γ) ⊢[PRAAx] eqb u' u * k + eqb v' u ≐ eqb v' u :=
      (congrAdd (congrMul (eqb_of_ne Prf.hyp0) (.eqRefl _)) (.eqRefl _)).eqTrans
        ((congrAdd (zero_mul _) (.eqRefl _)).eqTrans (zero_add _))
    have lhs_one : (neg (u' ≐ u) :: Γ) ⊢[PRAAx] k + eqb v u ≐ eqb u u * k + eqb v u :=
      congrAdd ((one_mul _).eqSymm.eqTrans (congrMul (eqb_of_eq (.eqRefl u)).eqSymm (.eqRefl _))) (.eqRefl _)
    have hle : (neg (u' ≐ u) :: Γ) ⊢[PRAAx] le two (eqb v' u) :=
      le_trans hk.wk (le_trans (le_add_right _ _)
        (le_congr (.eqRefl _) (lhs_one.eqTrans (d_u.wk.eqTrans rhs_zero)) (le_refl _)))
    have hlt : (neg (u' ≐ u) :: Γ) ⊢[PRAAx] lt (eqb v' u) two :=
      Order.lt_succ_of_le (Common.eqb_le_one v' u)
    exact le_lt_absurd _ hle hlt
  have d_v := hdec v hv
  have hcancel : Γ ⊢[PRAAx] eqb v v ≐ eqb v' v := by
    refine add_left_cancel (a := eqb u v * k) ?_
    exact d_v.eqTrans (congrAdd (congrMul (Common.congrEqb hu_eq (.eqRefl v)) (.eqRefl k)) (.eqRefl _)).eqSymm
  have hv_eq : Γ ⊢[PRAAx] v ≐ v' := by
    refine .orE (eq_or_ne v' v) (.eqSymm Prf.hyp0) ?_
    have abs : (neg (v' ≐ v) :: Γ) ⊢[PRAAx] one ≐ zero :=
      (eqb_of_eq (.eqRefl v)).eqSymm.eqTrans (hcancel.wk.eqTrans (eqb_of_ne Prf.hyp0))
    exact succ_ne_zero' (v ≐ v') abs
  exact .andI hu_eq hv_eq

end FirstBlockWords

section WordVariablePairing

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private def wordVarData (p F R S d L : PTm n) :=
  pairT (pairT (pairT p F) (pairT R S)) (pairT d L)
omit [Coefficients] in
ipra_subst wordVarData

def wordVarBody : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := sndT (var 1)
  let p := fstT a
  let F := sndT a
  let d := fstT c
  let L := sndT c
  jetMonomial p F (wordLength d L) (wordIndex d L (pw (succ d) (var 0)) one)
    (coeffUnit p F (fstT b) (sndT b))

/-- Table of single-variable degree-1 word monomials `Z_u` of length `L` in `jetMonomial` form. -/
def wordVarTable (p F R S d L : PTm n) :=
  sequence wordVarBody L (wordVarData p F R S d L)
omit [Coefficients] in
ipra_subst wordVarTable [subst_sequence, subst_wordVarData]

theorem word_var_table_at (p F R S d L u : PTm n) (hu : Γ ⊢[PRAAx] lt u L) :
    Γ ⊢[PRAAx] entry (wordVarTable p F R S d L) u ≐
      jetMonomial p F (wordLength d L) (wordIndex d L (pw (succ d) u) one) (coeffUnit p F R S) := by
  refine (sequence_decode wordVarBody hu).eqTrans ?_
  ipra_eval [wordVarBody, wordVarData, subst_jetMonomial, subst_wordLength,
    subst_wordIndex, subst_coeffUnit, pw]

theorem word_var_pair_product (p F R S d L u v k : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hu : Γ ⊢[PRAAx] lt u L) (hv : Γ ⊢[PRAAx] lt v L) :
    let N := wordLength d L
    let Z := wordVarTable p F R S d L
    Γ ⊢[PRAAx] jetMul p F R S N (jetPower p F R S N (entry Z u) k) (entry Z v) ≐
      jetMonomial p F N (firstBlockAddress d L u v k) (coeffUnit p F R S) := by
  intro N Z
  have posp := le_trans Common.one_le_two hp
  have hZu := word_var_table_at p F R S d L u hu
  have hZv := word_var_table_at p F R S d L v hv
  have hpow : Γ ⊢[PRAAx] jetPower p F R S N (entry Z u) k ≐
      jetMonomial p F N (wordIndex d L (pw (succ d) u) one * k) (coeffUnit p F R S) :=
    (jet_power_congr _ _ _ _ _ hZu (.eqRefl k)).eqTrans
      ((jet_monomial_power p F R S N (wordIndex d L (pw (succ d) u) one) (coeffUnit p F R S) k posp).eqTrans
        (jet_monomial_congr _ _ _ (.eqRefl _) (coeff_unit_power p F R S k hp hF hR)))
  have hidx : Γ ⊢[PRAAx]
      wordIndex d L (pw (succ d) u) one * k + wordIndex d L (pw (succ d) v) one ≐
        firstBlockAddress d L u v k := by
    unfold firstBlockAddress firstBlockWord letterIndex wordIndex
    ipra_rw [succ_eq_add_one k]
    ipra_ring
  exact (jet_mul_congr _ _ _ _ _ hpow hZv).eqTrans
    ((jet_monomial_mul p F R S N _ _ _ _ posp).eqTrans
      (jet_monomial_congr _ _ _ hidx (unit_square p F R S hp hF hR)))

def pairMonomialData (p F R S d L M W e m : PTm n) :=
  pairT (pairT (pairT p F) (pairT R S)) (pairT (pairT d L) (pairT (pairT M W) (pairT e m)))
omit [Coefficients] in
ipra_subst pairMonomialData

def pairMonomialBody : PTm 2 :=
  let u := fstT (var 1)
  let x := sndT (var 1)
  let a := fstT (fstT x)
  let b := sndT (fstT x)
  let c := fstT (sndT x)
  let mw := fstT (sndT (sndT x))
  let em := sndT (sndT (sndT x))
  let p := fstT a
  let F := sndT a
  let R := fstT b
  let S := sndT b
  let d := fstT c
  let L := sndT c
  let M := fstT mw
  let W := sndT mw
  let e := fstT em
  let m := sndT em
  jetMonomial p F (wordLength d L)
    (firstBlockAddress d L u (var 0) (pw p e))
    (coeffMul p F R S (frobeniusGram p F R S M W e m u (var 0)) (coeffUnit p F R S))

theorem pair_monomial_at (p F R S d L M W e m u v : PTm n) :
    Γ ⊢[PRAAx] inst2 pairMonomialBody v (pairT u (pairMonomialData p F R S d L M W e m)) ≐
      jetMonomial p F (wordLength d L)
        (firstBlockAddress d L u v (pw p e))
        (coeffMul p F R S (frobeniusGram p F R S M W e m u v) (coeffUnit p F R S)) := by
  ipra_eval [pairMonomialBody, pairMonomialData, subst_jetMonomial, subst_wordLength,
    subst_firstBlockAddress, pw, subst_coeffMul, subst_frobeniusGram, subst_coeffUnit]

/-- Expand `formPairing` on `wordVarTable` as an explicit double sum of monomials at
`firstBlockAddress d L u v (p^e)` with coefficients `frobeniusGram ... u v · coeffUnit`. -/
theorem form_pairing_word_vars [ModularCoefficients]
    (p F R S d L M W e m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F)) :
    Γ ⊢[PRAAx] formPairing p F R S (wordLength d L) L M (wordVarTable p F R S d L) W e m ≐
      nestedSum pairMonomialBody p F (wordLength d L) L L (pairMonomialData p F R S d L M W e m) := by
  unfold nestedSum
  refine pairing_columns (nestedBody pairMonomialBody) p F R S (wordLength d L) L M
    (wordVarTable p F R S d L) W e m
    (nestedData p F (wordLength d L) L (pairMonomialData p F R S d L M W e m)) hp hF hR ?_
  ipra_enter [hu] with [hp, hF, hR] using [subst_wordLength, subst_wordVarTable, pw,
    subst_resolvedForm, subst_nestedData, subst_pairMonomialData, subst_entry]
  ipra_scope u sh Δ shifting [p, F, R, S, d, L, M, W, e, m]
  have h2p := hp.andE₁
  have posp := le_trans Common.one_le_two h2p
  let N' := wordLength d' L'
  let Z' := wordVarTable p' F' R' S' d' L'
  let Zu_pow := jetPower p' F' R' S' N' (entry Z' u) (pw p' e')
  have hres : Δ ⊢[PRAAx] resolvedForm p' F' R' S' N' L' M' Z' W' e' m' u ≐
      jetSum (nestedBody (transposeBody gramCell)) p' F' N' L'
        (nestedData p' F' N' m' (pairT u (pairingData p' F' R' S' N' L' M' Z' W' e'))) :=
    (gram_rows p' F' R' S' N' L' M' Z' W' e' m' u h2p hF hR).eqTrans
      (nested_transpose gramCell p' F' N' m' L' (pairT u (pairingData p' F' R' S' N' L' M' Z' W' e')) posp)
  refine (jet_mul_congr p' F' R' S' N' (.eqRefl Zu_pow) hres).eqTrans ?_
  refine Prf.eqTrans ?_ (nested_at pairMonomialBody p' F' N' L' (pairMonomialData p' F' R' S' d' L' M' W' e' m') u).eqSymm
  refine jet_sum_product (nestedBody (transposeBody gramCell)) pairMonomialBody
    p' F' R' S' N' Zu_pow L'
    (nestedData p' F' N' m' (pairT u (pairingData p' F' R' S' N' L' M' Z' W' e')))
    (pairT u (pairMonomialData p' F' R' S' d' L' M' W' e' m')) posp ?_
  dsimp only [N', Z', Zu_pow]
  ipra_enter [hv] with [h2p, posp, hF, hR, hu] using [subst_nestedData, subst_pairT,
    subst_pairingData, subst_jetPower, subst_entry, subst_wordVarTable, subst_wordLength,
    subst_pairMonomialData, pw]
  ipra_scope v sh2 Δ2 shifting [p'' := p', F'' := F', R'' := R', S'' := S', d'' := d', L'' := L',
    M'' := M', W'' := W', e'' := e', m'' := m', u' := u]
  have h2p : Δ2 ⊢[PRAAx] le two p'' := by simpa [Δ2, Δ, p'', p', Fm.shift, Syn.shift] using h2p
  have posp : Δ2 ⊢[PRAAx] le one p'' := by simpa [Δ2, Δ, p'', p', Fm.shift, Syn.shift] using posp
  have hF : Δ2 ⊢[PRAAx] le one F'' := by simpa [Δ2, Δ, F'', F', Fm.shift, Syn.shift] using hF
  have hR : Δ2 ⊢[PRAAx] lt R'' (pw p'' F'') := by
    simpa [Δ2, Δ, R'', R', p'', p', F'', F', Fm.shift, Syn.shift] using hR
  have hu : Δ2 ⊢[PRAAx] lt u' L'' := by
    simpa [Δ2, Δ, u', u, L'', L', Fm.shift, Syn.shift, Syn.subst_var] using hu
  let N'' := wordLength d'' L''
  let Z'' := wordVarTable p'' F'' R'' S'' d'' L''
  let Zu_pow2 := jetPower p'' F'' R'' S'' N'' (entry Z'' u') (pw p'' e'')
  let gram := frobeniusGram p'' F'' R'' S'' M'' W'' e'' m'' u' v
  have hcol := gram_column p'' F'' R'' S'' N'' L'' M'' Z'' W'' e'' m'' u' v posp
  have hmul_comm : Δ2 ⊢[PRAAx] jetMul p'' F'' R'' S'' N'' Zu_pow2 (jetAct p'' F'' R'' S'' N'' gram (entry Z'' v)) ≐
      jetAct p'' F'' R'' S'' N'' gram (jetMul p'' F'' R'' S'' N'' Zu_pow2 (entry Z'' v)) :=
    (jet_mul_comm p'' F'' R'' S'' N'' Zu_pow2 (jetAct p'' F'' R'' S'' N'' gram (entry Z'' v)) posp hF).eqTrans
      ((jet_act_mul p'' F'' R'' S'' N'' gram (entry Z'' v) Zu_pow2 h2p hF hR).eqTrans
        (jet_act_congr p'' F'' R'' S'' N'' (.eqRefl gram) (jet_mul_comm p'' F'' R'' S'' N'' (entry Z'' v) Zu_pow2 posp hF)))
  have hprod := word_var_pair_product p'' F'' R'' S'' d'' L'' u' v (pw p'' e'') h2p hF hR hu hv
  exact (jet_mul_congr p'' F'' R'' S'' N'' (.eqRefl Zu_pow2) hcol).eqTrans
    (hmul_comm.eqTrans
      ((jet_act_congr p'' F'' R'' S'' N'' (.eqRefl gram) hprod).eqTrans
        ((jet_act_monomial p'' F'' R'' S'' N'' gram (firstBlockAddress d'' L'' u' v (pw p'' e'')) (coeffUnit p'' F'' R'' S'') posp).eqTrans
          (pair_monomial_at p'' F'' R'' S'' d'' L'' M'' W'' e'' m'' u' v).eqSymm)))

/-- Exact coefficient of `formPairing` on `wordVarTable` at `firstBlockAddress d L u v (p^e)`
whenever `1 ≤ e` and `p^e + 1 ≤ d`. -/
theorem form_pairing_first_block_entry [ModularCoefficients]
    (p F R S d L M W e m u v : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (he : Γ ⊢[PRAAx] le one e) (room : Γ ⊢[PRAAx] le (succ (pw p e)) d)
    (hu : Γ ⊢[PRAAx] lt u L) (hv : Γ ⊢[PRAAx] lt v L) :
    let addr := firstBlockAddress d L u v (pw p e)
    Γ ⊢[PRAAx] entry (formPairing p F R S (wordLength d L) L M (wordVarTable p F R S d L) W e m) addr ≐
      coeffMul p F R S (frobeniusGram p F R S M W e m u v) (coeffUnit p F R S) := by
  intro addr
  dsimp only [addr]
  have h2p := hp.andE₁
  have posp := le_trans Common.one_le_two h2p
  have hk : Γ ⊢[PRAAx] le two (pw p e) :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm h2p) (pw_le_pw_exp posp he)
  have hlt : Γ ⊢[PRAAx] lt (firstBlockAddress d L u v (pw p e)) (wordLength d L) :=
    first_block_address_lt d L u v (pw p e) hu hv room
  have hform := entry_congr (form_pairing_word_vars p F R S d L M W e m hp hF hR)
    (.eqRefl (firstBlockAddress d L u v (pw p e)))
  unfold nestedSum at hform
  let N0 := wordLength d L
  let pmd0 := pairMonomialData p F R S d L M W e m
  let nd0 := nestedData p F N0 L pmd0
  let addr0 := firstBlockAddress d L u v (pw p e)
  refine hform.eqTrans ((jet_sum_at (nestedBody pairMonomialBody) p F N0 L nd0 addr0 hlt).eqTrans ?_)
  refine (fold_single_slot (jetSlice (nestedBody pairMonomialBody)) p F L
      (pairT addr0 nd0) u posp hu ?_).eqTrans ?_
  · dsimp only [addr0, nd0, pmd0, N0]
    ipra_enter [hu', hneu] with [h2p, posp, hk, room, hu, hv, hlt] using
      [subst_pairT, subst_nestedData, subst_pairMonomialData, subst_wordLength, subst_firstBlockAddress,
       subst_coeffZero, pw, Syn.subst_shift, Syn.shift_subst]
    ipra_scope u' sh Δ shifting [p, F, R, S, d, L, M, W, e, m, u_t := u, v_t := v]
    let N' := wordLength d' L'
    let addr' := firstBlockAddress d' L' u_t v_t (pw p' e')
    let pmd' := pairMonomialData p' F' R' S' d' L' M' W' e' m'
    refine (jet_slice_at (nestedBody pairMonomialBody) addr' (nestedData p' F' N' L' pmd') u').eqTrans ?_
    refine (entry_congr (nested_at pairMonomialBody p' F' N' L' pmd' u') (.eqRefl addr')).eqTrans ?_
    refine (jet_sum_at pairMonomialBody p' F' N' L' (pairT u' pmd') addr' hlt).eqTrans ?_
    refine fold_zero (jetSlice pairMonomialBody) p' F' L' (pairT addr' (pairT u' pmd')) ?_
    dsimp only [addr', pmd']
    ipra_enter [hv'] with [hk, room, hu, hv, hu', hneu, hlt] using
      [subst_pairT, subst_pairMonomialData, subst_coeffZero, subst_wordLength, subst_firstBlockAddress, pw]
    ipra_scope v' sh2 Δ2 shifting
      [p'' := p', F'' := F', R'' := R', S'' := S', d'' := d', L'' := L', M'' := M', W'' := W',
       e'' := e', m'' := m', u_t' := u_t, v_t' := v_t, u'' := u']
    let N'' := wordLength d'' L''
    let addr'' := firstBlockAddress d'' L'' u_t' v_t' (pw p'' e'')
    let pmd'' := pairMonomialData p'' F'' R'' S'' d'' L'' M'' W'' e'' m''
    have hk : Δ2 ⊢[PRAAx] le two (pw p'' e'') := by
      simpa [Δ2, Δ, p'', p', e'', e', Fm.shift, Syn.shift] using hk
    have room : Δ2 ⊢[PRAAx] le (succ (pw p'' e'')) d'' := by
      simpa [Δ2, Δ, p'', p', e'', e', d'', d', Fm.shift, Syn.shift] using room
    have hu : Δ2 ⊢[PRAAx] lt u_t' L'' := by
      simpa [Δ2, Δ, u_t', u_t, L'', L', Fm.shift, Syn.shift] using hu
    have hv : Δ2 ⊢[PRAAx] lt v_t' L'' := by
      simpa [Δ2, Δ, v_t', v_t, L'', L', Fm.shift, Syn.shift] using hv
    have hu' : Δ2 ⊢[PRAAx] lt u'' L'' := by
      simpa [Δ2, Δ, u'', u', L'', L', Fm.shift, Syn.shift, Syn.subst_var] using hu'
    have hneu : Δ2 ⊢[PRAAx] neg (u_t' ≐ u'') := by
      simpa [Δ2, Δ, u_t', u_t, u'', u', Fm.shift, Syn.shift, Syn.subst_var] using hneu
    have hlt : Δ2 ⊢[PRAAx] lt addr'' N'' := by
      simpa [Δ2, Δ, addr'', N'', d'', d', L'', L', u_t', u_t, v_t', v_t, p'', p', e'', e',
        Fm.shift, Syn.shift] using hlt
    refine (jet_slice_at pairMonomialBody addr'' (pairT u'' pmd'') v').eqTrans ?_
    refine (entry_congr (pair_monomial_at p'' F'' R'' S'' d'' L'' M'' W'' e'' m'' u'' v') (.eqRefl addr'')).eqTrans ?_
    refine jet_monomial_miss p'' F'' N'' (firstBlockAddress d'' L'' u'' v' (pw p'' e''))
      (coeffMul p'' F'' R'' S'' (frobeniusGram p'' F'' R'' S'' M'' W'' e'' m'' u'' v') (coeffUnit p'' F'' R'' S''))
      addr'' hlt (.impI ?_)
    have hinj := (first_block_address_injective d'' L'' u'' v' u_t' v_t' (pw p'' e'')
      hk.wk room.wk hu'.wk hv'.wk hu.wk hv.wk Prf.hyp0).andE₁
    exact hneu.wk.impE hinj.eqSymm
  · have hinner : Γ ⊢[PRAAx]
        inst2 (jetSlice (nestedBody pairMonomialBody)) u (pairT addr0 nd0) ≐
          coeffMul p F R S (frobeniusGram p F R S M W e m u v) (coeffUnit p F R S) := by
      refine (jet_slice_at (nestedBody pairMonomialBody) addr0 nd0 u).eqTrans ?_
      refine (entry_congr (nested_at pairMonomialBody p F N0 L pmd0 u) (.eqRefl addr0)).eqTrans ?_
      refine (jet_sum_at pairMonomialBody p F N0 L (pairT u pmd0) addr0 hlt).eqTrans ?_
      refine (fold_single_slot (jetSlice pairMonomialBody) p F L (pairT addr0 (pairT u pmd0)) v posp hv ?_).eqTrans ?_
      · dsimp only [addr0, pmd0]
        ipra_enter [hv', hnev] with [hk, room, hu, hv, hlt] using
          [subst_pairT, subst_pairMonomialData, subst_coeffZero, subst_wordLength, subst_firstBlockAddress,
           pw, Syn.subst_shift, Syn.shift_subst]
        ipra_scope v' sh Δ shifting [p, F, R, S, d, L, M, W, e, m, u_t := u, v_t := v]
        let N' := wordLength d' L'
        let addr' := firstBlockAddress d' L' u_t v_t (pw p' e')
        let pmd' := pairMonomialData p' F' R' S' d' L' M' W' e' m'
        refine (jet_slice_at pairMonomialBody addr' (pairT u_t pmd') v').eqTrans ?_
        refine (entry_congr (pair_monomial_at p' F' R' S' d' L' M' W' e' m' u_t v') (.eqRefl addr')).eqTrans ?_
        refine jet_monomial_miss p' F' N' (firstBlockAddress d' L' u_t v' (pw p' e'))
          (coeffMul p' F' R' S' (frobeniusGram p' F' R' S' M' W' e' m' u_t v') (coeffUnit p' F' R' S'))
          addr' hlt (.impI ?_)
        have hinj := (first_block_address_injective d' L' u_t v' u_t v_t (pw p' e')
          hk.wk room.wk hu.wk hv'.wk hu.wk hv.wk Prf.hyp0).andE₂
        exact hnev.wk.impE hinj.eqSymm
      · have hv_hit : Γ ⊢[PRAAx]
            inst2 (jetSlice pairMonomialBody) v (pairT addr0 (pairT u pmd0)) ≐
              coeffMul p F R S (frobeniusGram p F R S M W e m u v) (coeffUnit p F R S) := by
          refine (jet_slice_at pairMonomialBody addr0 (pairT u pmd0) v).eqTrans ?_
          refine (entry_congr (pair_monomial_at p F R S d L M W e m u v) (.eqRefl addr0)).eqTrans ?_
          exact jet_monomial_hit p F N0 addr0
            (coeffMul p F R S (frobeniusGram p F R S M W e m u v) (coeffUnit p F R S)) addr0 hlt (.eqRefl addr0)
        exact (sum_congr p F (.eqRefl (coeffZero p F)) hv_hit).eqTrans
          (zero_add_product p F R S (frobeniusGram p F R S M W e m u v) (coeffUnit p F R S) posp)
    exact (sum_congr p F (.eqRefl (coeffZero p F)) hinner).eqTrans
      (zero_add_product p F R S (frobeniusGram p F R S M W e m u v) (coeffUnit p F R S) posp)

/-- When Frobenius `x ↦ x^(p^e)` fixes entries in columns `u` and `v`, `frobeniusGram` is symmetric
between `(u, v)` and `(v, u)`. -/
theorem fixed_frobenius_gram_symmetric (p F R S M W e m u v : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hF : Γ ⊢[PRAAx] le one F)
    (hu_fix : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      coeffPower (Syn.shift p) (Syn.shift F) (Syn.shift R) (Syn.shift S)
        (entry (entry (Syn.shift M) (var 0)) (Syn.shift u)) (pw (Syn.shift p) (Syn.shift e)) ≐
        entry (entry (Syn.shift M) (var 0)) (Syn.shift u)))
    (hv_fix : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      coeffPower (Syn.shift p) (Syn.shift F) (Syn.shift R) (Syn.shift S)
        (entry (entry (Syn.shift M) (var 0)) (Syn.shift v)) (pw (Syn.shift p) (Syn.shift e)) ≐
        entry (entry (Syn.shift M) (var 0)) (Syn.shift v))) :
    Γ ⊢[PRAAx] frobeniusGram p F R S M W e m u v ≐ frobeniusGram p F R S M W e m v u := by
  unfold frobeniusGram
  refine fold_congr gramBody gramBody p F m _ _ ?_
  ipra_enter [hh] with [hp, hF] using [subst_gramData, subst_coeffPower, subst_entry, pw]
  ipra_scope h sh Δ shifting [p, F, R, S, M, W, e, u, v]
  have huf := hu_fix.allOpen.wk.impE hh
  have hvf := hv_fix.allOpen.wk.impE hh
  refine (gram_term_at p' F' R' S' M' W' e' u' v' h).eqTrans ?_
  refine Prf.eqTrans ?_ (gram_term_at p' F' R' S' M' W' e' v' u' h).eqSymm
  unfold gramTerm
  exact scalar_right_congr p' F' (entry W' h)
    ((mul_pair_congr p' F' R' S' huf (.eqRefl _)).eqTrans
      ((coeff_mul_comm p' F' R' S' _ _ hp hF).eqTrans (mul_pair_congr p' F' R' S' hvf.eqSymm (.eqRefl _))))

/-- Every matrix whose entries in columns `u` and `v` lie in the prime scalar subfield `𝔽_p · e₀`
has symmetric `frobeniusGram` at `(u, v)` and `(v, u)` for every Frobenius exponent `e`. -/
theorem scalar_frobenius_gram_symmetric [ModularCoefficients] [MonicCoefficients]
    (p F R S M C W e m u v : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hu_sc : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      entry (entry (Syn.shift M) (var 0)) (Syn.shift u) ≐
        coeffScale (Syn.shift p) (Syn.shift F)
          (entry (entry (Syn.shift C) (var 0)) (Syn.shift u))
          (basis (Syn.shift p) (Syn.shift F) zero)))
    (hv_sc : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      entry (entry (Syn.shift M) (var 0)) (Syn.shift v) ≐
        coeffScale (Syn.shift p) (Syn.shift F)
          (entry (entry (Syn.shift C) (var 0)) (Syn.shift v))
          (basis (Syn.shift p) (Syn.shift F) zero))) :
    Γ ⊢[PRAAx] frobeniusGram p F R S M W e m u v ≐ frobeniusGram p F R S M W e m v u := by
  have posp := le_trans Common.one_le_two hp.andE₁
  refine fixed_frobenius_gram_symmetric p F R S M W e m u v posp hF ?_ ?_
  · ipra_enter [hh] with [hp, hF, hR] using [subst_coeffPower, subst_entry, subst_coeffScale, subst_basis, subst_prime, pw]
    ipra_scope h sh Δ shifting [p, F, R, S, M, C, e, u]
    have hsc := hu_sc.allOpen.wk.impE hh
    exact (coeff_power_congr _ _ _ _ hsc (.eqRefl _)).eqTrans
      ((scalar_fermat_pow p' F' R' S' (entry (entry C' h) u') e' hp hF hR).eqTrans hsc.eqSymm)
  · ipra_enter [hh] with [hp, hF, hR] using [subst_coeffPower, subst_entry, subst_coeffScale, subst_basis, subst_prime, pw]
    ipra_scope h sh Δ shifting [p, F, R, S, M, C, e, v]
    have hsc := hv_sc.allOpen.wk.impE hh
    exact (coeff_power_congr _ _ _ _ hsc (.eqRefl _)).eqTrans
      ((scalar_fermat_pow p' F' R' S' (entry (entry C' h) v') e' hp hF hR).eqTrans hsc.eqSymm)

/-- Symmetry of the first-block `formPairing` entry for scalar-entry matrices. -/
theorem scalar_form_pairing_first_block_symmetric [ModularCoefficients] [MonicCoefficients]
    (p F R S d L M C W e m u v : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (he : Γ ⊢[PRAAx] le one e) (room : Γ ⊢[PRAAx] le (succ (pw p e)) d)
    (hu : Γ ⊢[PRAAx] lt u L) (hv : Γ ⊢[PRAAx] lt v L)
    (hu_sc : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      entry (entry (Syn.shift M) (var 0)) (Syn.shift u) ≐
        coeffScale (Syn.shift p) (Syn.shift F)
          (entry (entry (Syn.shift C) (var 0)) (Syn.shift u))
          (basis (Syn.shift p) (Syn.shift F) zero)))
    (hv_sc : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      entry (entry (Syn.shift M) (var 0)) (Syn.shift v) ≐
        coeffScale (Syn.shift p) (Syn.shift F)
          (entry (entry (Syn.shift C) (var 0)) (Syn.shift v))
          (basis (Syn.shift p) (Syn.shift F) zero))) :
    let N := wordLength d L
    let F_pair := formPairing p F R S N L M (wordVarTable p F R S d L) W e m
    Γ ⊢[PRAAx] entry F_pair (firstBlockAddress d L u v (pw p e)) ≐
      entry F_pair (firstBlockAddress d L v u (pw p e)) := by
  intro N F_pair
  have h1 := form_pairing_first_block_entry p F R S d L M W e m u v hp hF hR he room hu hv
  have h2 := form_pairing_first_block_entry p F R S d L M W e m v u hp hF hR he room hv hu
  have hsym := scalar_frobenius_gram_symmetric p F R S M C W e m u v hp hF hR hu_sc hv_sc
  exact h1.eqTrans ((mul_pair_congr p F R S hsym (.eqRefl _)).eqTrans h2.eqSymm)

end WordVariablePairing

section CyclotomicFirstBlockAsymmetry

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- In any non-trivial monic coordinate packet, `coeffUnit ≠ coeffZero`. -/
theorem coeff_unit_ne_zero [Coefficients] [MonicCoefficients] [CoordinateCoefficients]
    (q F R S : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] neg (coeffUnit q F R S ≐ coeffZero q F) := by
  have hF0 : Γ ⊢[PRAAx] lt zero F := hF
  have hu : Γ ⊢[PRAAx] entry (coeffUnit q F R S) zero ≐ one :=
    (entry_congr (MonicCoefficients.unit_basis q F R S hq hF hR) (.eqRefl zero)).eqTrans
      ((basis_at q F zero zero hq hF0).eqTrans (eqb_of_eq (.eqRefl zero)))
  have hz : Γ ⊢[PRAAx] entry (coeffZero q F) zero ≐ zero := by
    rw [CoordinateCoefficients.coordinate_zero]
    exact LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetResidueProducts.zero_coordinates_at
      _ _ _ (LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueZeroFold.packed_zero_coordinates q F) hF0
  refine .impI ?_
  exact succ_ne_zero' _ (hu.wk.eqSymm.eqTrans ((entry_congr .hyp0 (.eqRefl zero)).eqTrans hz.wk))

/-- Iterating `T := unitAction H (negativePower p H e)` twice sends label `K_u` to `p^(e+e) · K_u (mod H)`. -/
theorem negative_power_route_square_residue (p H e u : PTm n)
    (hH : Γ ⊢[PRAAx] le one H) (hp : Γ ⊢[PRAAx] prime p)
    (nd : Γ ⊢[PRAAx] neg (dvd p H)) (hu : Γ ⊢[PRAAx] lt u (phi H)) :
    let T := unitAction H (negativePower p H e)
    let v := entry T u
    Γ ⊢[PRAAx] lt v (phi H) ⋏ lt (entry T v) (phi H) ⋏
      (label H (entry T v) ≐ rem (pw p (e + e) * label H u) H) := by
  intro T v
  have pos := Common.pos_of_one_le hH
  have cop := gcd_prime hp nd
  have np := LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.negative_product p H e hH cop
  have act1 := unit_action_label H (negativePower p H e)
    (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.negativeInverse p H e) u hH np hu
  have act2 := unit_action_label H (negativePower p H e)
    (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.negativeInverse p H e) v hH np act1.andE₁
  have sign : Γ ⊢[PRAAx] rem (monus H one * monus H one) H ≐ rem one H := by
    refine rem_eq_of_eq pos (k₁ := one) (k₂ := monus H one) ?_
    ipra_lc (1 - 𝔞 (monus H one)) * natEq (eq_add_of_le hH)
  have hmul : Γ ⊢[PRAAx]
      monus H one * pw p e * (monus H one * pw p e) ≐
        monus H one * monus H one * pw p (e + e) :=
    (show Γ ⊢[PRAAx] monus H one * pw p e * (monus H one * pw p e) ≐
        monus H one * monus H one * (pw p e * pw p e) by ipra_ring).eqTrans
      (congrMul (.eqRefl _) (pw_add p e e).eqSymm)
  have hrem_sq : Γ ⊢[PRAAx]
      rem (negativePower p H e * rem (negativePower p H e * label H u) H) H ≐
        rem (pw p (e + e) * label H u) H := by
    refine (LeanProofs.IPRA.Foundations.ChineseRemainder.rem_mul_congr_both pos
      (Division.rem_idempotent pos)
      ((Division.rem_idempotent pos).eqTrans
        (LeanProofs.IPRA.Foundations.ChineseRemainder.rem_mul_congr_both pos
          (Division.rem_idempotent pos) (.eqRefl _)))).eqTrans ?_
    have hassoc : Γ ⊢[PRAAx]
        monus H one * pw p e * (monus H one * pw p e * label H u) ≐
          monus H one * pw p e * (monus H one * pw p e) * label H u := by ipra_ring
    refine (congrAp2 remF (hassoc.eqTrans (congrMul hmul (.eqRefl _))) (.eqRefl H)).eqTrans ?_
    exact (LeanProofs.IPRA.Foundations.ChineseRemainder.rem_mul_congr_both pos
      (LeanProofs.IPRA.Foundations.ChineseRemainder.rem_mul_congr_both pos sign (.eqRefl _))
      (.eqRefl _)).eqTrans (congrAp2 remF (congrMul (one_mul _) (.eqRefl _)) (.eqRefl H))
  have hlab : Γ ⊢[PRAAx] label H (entry T v) ≐ rem (pw p (e + e) * label H u) H :=
    act2.andE₂.eqTrans ((congrAp2 remF (congrMul (.eqRefl _) act1.andE₂) (.eqRefl H)).eqTrans hrem_sq)
  exact .andI act1.andE₁ (.andI act2.andE₁ hlab)

/-- Whenever `p^(2e) ≢ 1 (mod H)` with `p ∤ H`, the cyclotomic route `T` is neither a fixed
point nor an involution at any site `u < φ(H)`. -/
theorem negative_power_route_not_involution (p H e u : PTm n)
    (hH : Γ ⊢[PRAAx] le one H) (hp : Γ ⊢[PRAAx] prime p)
    (nd : Γ ⊢[PRAAx] neg (dvd p H))
    (hni : Γ ⊢[PRAAx] neg (rem (pw p (e + e)) H ≐ rem one H))
    (hu : Γ ⊢[PRAAx] lt u (phi H)) :
    let T := unitAction H (negativePower p H e)
    let v := entry T u
    Γ ⊢[PRAAx] lt v (phi H) ⋏ neg (u ≐ v) ⋏ neg (entry T v ≐ u) := by
  intro T v
  have pos := Common.pos_of_one_le hH
  have hsq := negative_power_route_square_residue p H e u hH hp nd hu
  have hno_inv : Γ ⊢[PRAAx] neg (entry T v ≐ u) := by
    refine .impI ?_
    have hlab_u : ((entry T v ≐ u) :: Γ) ⊢[PRAAx] label H u ≐ label H (entry T v) := by
      have hp0 : ((entry T v ≐ u) :: Γ) ⊢[PRAAx] entry T v ≐ u := Prf.hyp0
      ipra_rw [hp0.eqSymm] using [subst_label]
    have hlab : ((entry T v ≐ u) :: Γ) ⊢[PRAAx]
        rem (label H u) H ≐ rem (pw p (e + e) * label H u) H :=
      (Division.div_mod_of_lt pos (below H u hu)).andE₂.wk.eqTrans
        (hlab_u.eqTrans hsq.andE₂.andE₂.wk)
    have hpw1 : Γ ⊢[PRAAx] one + monus (pw p (e + e)) one ≐ pw p (e + e) :=
      (eq_add_of_le (pw_one_le (le_trans Common.one_le_two hp.andE₁) (e + e))).eqSymm
    have hsplit : Γ ⊢[PRAAx] pw p (e + e) * label H u ≐
        label H u + monus (pw p (e + e)) one * label H u := by
      ipra_lc -𝔞 (label H u) * natEq hpw1
    have pos' : ((entry T v ≐ u) :: Γ) ⊢[PRAAx] H ≐ succ (pred H) := pos.wk
    have hrem_eq : ((entry T v ≐ u) :: Γ) ⊢[PRAAx]
        rem (label H u) (succ (pred H)) ≐
          rem (label H u + monus (pw p (e + e)) one * label H u) (succ (pred H)) :=
      (congrAp2 remF (.eqRefl _) pos'.eqSymm).eqTrans
        ((hlab.eqTrans (congrAp2 remF hsplit.wk (.eqRefl H))).eqTrans
          (congrAp2 remF (.eqRefl _) pos'))
    have hdvd_prod : ((entry T v ≐ u) :: Γ) ⊢[PRAAx] dvd H (monus (pw p (e + e)) one * label H u) :=
      dvd_congr_left pos'.eqSymm (dvd_of_rem_eq hrem_eq)
    have hdvd : ((entry T v ≐ u) :: Γ) ⊢[PRAAx] dvd H (monus (pw p (e + e)) one) :=
      gauss pos' (unit_label H u hH hu).wk
        (dvd_congr (mul_comm _ _) hdvd_prod)
    have heq := eq_of_dvd' pos' hdvd
    have hrem_one : ((entry T v ≐ u) :: Γ) ⊢[PRAAx] rem (pw p (e + e)) H ≐ rem one H := by
      refine rem_eq_of_eq pos' (k₁ := zero) (k₂ := quo (monus (pw p (e + e)) one) H) ?_
      ipra_lc -natEq hpw1.wk + natEq heq
    exact hni.wk.impE hrem_one
  have hno_fix : Γ ⊢[PRAAx] neg (u ≐ v) := by
    refine .impI ?_
    have heq_vv : ((u ≐ v) :: Γ) ⊢[PRAAx] entry T v ≐ u :=
      (entry_congr (.eqRefl T) Prf.hyp0.eqSymm).eqTrans Prf.hyp0.eqSymm
    exact hno_inv.wk.impE heq_vv
  exact .andI hsq.andE₁ (.andI hno_fix hno_inv)

/-- Exact unit and zero first-block entries of the cyclotomic tower `formPairing` at site `u < φ(H)`. -/
theorem tower_fourier_first_block_entry [Coefficients] [ModularCoefficients]
    [MonicCoefficients] [CoordinateCoefficients]
    (p G N A I a T S₀ m H E_gaps r scale w_mult Z_k d i u : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G)
    (hI : Γ ⊢[PRAAx] le one I) (sizeG : Γ ⊢[PRAAx] lt (succ G) N)
    (ha : Γ ⊢[PRAAx] le two a) (hA1 : Γ ⊢[PRAAx] entry A a ≐ one)
    (highp : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift p) (entry (Syn.shift A) (var 0))))
    (hm : Γ ⊢[PRAAx] le I (pw p m))
    (hH : Γ ⊢[PRAAx] le one H) (nd : Γ ⊢[PRAAx] neg (dvd p H))
    (rootk :
      let r1 := generatorRelation p a (residueVector p a A)
      Γ ⊢[PRAAx] separatedPowers p a r1 S₀ Z_k H)
    (norm : Γ ⊢[PRAAx] rem (H * w_mult * (scale * scale)) p ≐ one)
    (hi : Γ ⊢[PRAAx] lt i r) (he : Γ ⊢[PRAAx] le one (entry E_gaps i))
    (room : Γ ⊢[PRAAx] le (succ (pw p (entry E_gaps i))) d)
    (hu : Γ ⊢[PRAAx] lt u (phi H)) :
    let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
    let w_I := coeffPower p G rI T (basis p G one) (pw p m)
    let Z_I := packedEval p G rI T w_I a Z_k
    let M := fourierTable p G rI T (phi H) H Z_I (labels H) scale
    let e_i := entry E_gaps i
    let T_i := unitAction H (negativePower p H e_i)
    let F_pair := formPairing p G rI T (wordLength d (phi H)) (phi H) M
      (wordVarTable p G rI T d (phi H)) (constantWeights H w_mult) e_i H
    Γ ⊢[PRAAx]
      (entry F_pair (firstBlockAddress d (phi H) u (entry T_i u) (pw p e_i)) ≐ coeffUnit p G rI T) ⋏
      Fm.all (lt (var 0) (Syn.shift (phi H)) ⟶ neg (Syn.shift (entry T_i u) ≐ var 0) ⟶
        entry (Syn.shift F_pair)
          (firstBlockAddress (Syn.shift d) (Syn.shift (phi H)) (Syn.shift u) (var 0)
            (pw (Syn.shift p) (Syn.shift e_i))) ≐
          coeffZero (Syn.shift p) (Syn.shift G)) := by
  intro rI w_I Z_I M e_i T_i F_pair
  have h2p := hp.andE₁
  have posp := le_trans Common.one_le_two h2p
  have hG1 := le_trans Common.one_le_two hG
  have hrI : Γ ⊢[PRAAx] lt rI (pw p G) := generator_relation_lt p G _ posp
  have inj := distinct_labels H hH
  have perm := partner_permutations p H E_gaps r hH hp nd
  have hlabels := partner_labels p H E_gaps r hH hp nd
  have hgram := tower_residue_fourier_gram p G N A I a T S₀ m H (phi H) (labels H)
    (inverseTable p H E_gaps r) (forwardTable p H E_gaps r) E_gaps r scale w_mult Z_k i u
    hp hG hGI hI sizeG ha hA1 highp hm hH rootk inj norm perm hlabels hi hu
  have hfw : Γ ⊢[PRAAx] entry (entry (forwardTable p H E_gaps r) i) u ≐ entry T_i u :=
    entry_congr (forward_at p H E_gaps r i hi) (.eqRefl u)
  have hgram' : Γ ⊢[PRAAx] gramRow p G rI T (phi H) M (constantWeights H w_mult) e_i H u (entry T_i u) := by
    ipra_rw [hfw.eqSymm] using [subst_gramRow]
    exact hgram
  exact gram_row_first_block_entries p G rI T d (phi H) M (constantWeights H w_mult) e_i H u (entry T_i u)
    hp hG1 hrI he room hu (negative_power_route_square_residue p H e_i u hH hp nd hu).andE₁ hgram'

where
  gram_row_first_block_entries
      (p G rI T d L M W e m u j : PTm n)
      (hp : Γ ⊢[PRAAx] prime p) (hG : Γ ⊢[PRAAx] le one G) (hrI : Γ ⊢[PRAAx] lt rI (pw p G))
      (he : Γ ⊢[PRAAx] le one e) (room : Γ ⊢[PRAAx] le (succ (pw p e)) d)
      (hu : Γ ⊢[PRAAx] lt u L) (hj : Γ ⊢[PRAAx] lt j L)
      (hrow : Γ ⊢[PRAAx] gramRow p G rI T L M W e m u j) :
      let F_pair := formPairing p G rI T (wordLength d L) L M (wordVarTable p G rI T d L) W e m
      Γ ⊢[PRAAx]
        (entry F_pair (firstBlockAddress d L u j (pw p e)) ≐ coeffUnit p G rI T) ⋏
        Fm.all (lt (var 0) (Syn.shift L) ⟶ neg (Syn.shift j ≐ var 0) ⟶
          entry (Syn.shift F_pair)
            (firstBlockAddress (Syn.shift d) (Syn.shift L) (Syn.shift u) (var 0)
              (pw (Syn.shift p) (Syn.shift e))) ≐
            coeffZero (Syn.shift p) (Syn.shift G)) := by
    intro F_pair
    have hdiag : Γ ⊢[PRAAx] entry F_pair (firstBlockAddress d L u j (pw p e)) ≐ coeffUnit p G rI T :=
      (form_pairing_first_block_entry p G rI T d L M W e m u j hp hG hrI he room hu hj).eqTrans
        ((mul_pair_congr p G rI T hrow.andE₁ (.eqRefl _)).eqTrans (unit_square p G rI T hp.andE₁ hG hrI))
    have hoff : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶ neg (Syn.shift j ≐ var 0) ⟶
        entry (Syn.shift F_pair)
          (firstBlockAddress (Syn.shift d) (Syn.shift L) (Syn.shift u) (var 0)
            (pw (Syn.shift p) (Syn.shift e))) ≐
          coeffZero (Syn.shift p) (Syn.shift G)) := by
      unfold F_pair
      have hro := hrow.andE₂
      ipra_enter [hv, hne] with [hp, hG, hrI, he, room, hu] using
        [subst_formPairing, subst_wordLength, subst_wordVarTable, subst_firstBlockAddress,
         subst_coeffUnit, subst_coeffZero, subst_entry, subst_frobeniusGram, subst_prime,
         pw, Syn.subst_shift, Syn.shift_subst]
      ipra_scope v sh Δ shifting [p, G, rI, T, d, L, M, W, e, m, u, j]
      have hzv : Δ ⊢[PRAAx] frobeniusGram p' G' rI' T' M' W' e' m' u' v ≐ coeffZero p' G' :=
        (hro.allOpen.wk2.impE hv).impE hne
      exact (form_pairing_first_block_entry p' G' rI' T' d' L' M' W' e' m' u' v hp hG hrI he room hu hv).eqTrans
        ((mul_pair_congr p' G' rI' T' hzv (.eqRefl _)).eqTrans (empty_left_product p' G' rI' T' _))
    exact .andI hdiag hoff

/-- Asymmetry of the first-block cyclotomic tower pairing whenever `p^(2 e_i) ≢ 1 (mod H)`
at `u < φ(H)` and `v := entry (unitAction H (negativePower p H e_i)) u`. -/
theorem fourier_first_block_asymmetry [Coefficients] [ModularCoefficients]
    [MonicCoefficients] [CoordinateCoefficients]
    (p G N A I a T S₀ m H E_gaps r scale w_mult Z_k d i u : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G)
    (hI : Γ ⊢[PRAAx] le one I) (sizeG : Γ ⊢[PRAAx] lt (succ G) N)
    (ha : Γ ⊢[PRAAx] le two a) (hA1 : Γ ⊢[PRAAx] entry A a ≐ one)
    (highp : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift p) (entry (Syn.shift A) (var 0))))
    (hm : Γ ⊢[PRAAx] le I (pw p m))
    (hH : Γ ⊢[PRAAx] le one H) (nd : Γ ⊢[PRAAx] neg (dvd p H))
    (rootk :
      let r1 := generatorRelation p a (residueVector p a A)
      Γ ⊢[PRAAx] separatedPowers p a r1 S₀ Z_k H)
    (norm : Γ ⊢[PRAAx] rem (H * w_mult * (scale * scale)) p ≐ one)
    (hi : Γ ⊢[PRAAx] lt i r) (he : Γ ⊢[PRAAx] le one (entry E_gaps i))
    (room : Γ ⊢[PRAAx] le (succ (pw p (entry E_gaps i))) d)
    (hu : Γ ⊢[PRAAx] lt u (phi H))
    (hni : Γ ⊢[PRAAx] neg (rem (pw p (entry E_gaps i + entry E_gaps i)) H ≐ rem one H)) :
    let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
    let w_I := coeffPower p G rI T (basis p G one) (pw p m)
    let Z_I := packedEval p G rI T w_I a Z_k
    let M := fourierTable p G rI T (phi H) H Z_I (labels H) scale
    let e_i := entry E_gaps i
    let T_i := unitAction H (negativePower p H e_i)
    let v := entry T_i u
    let F_pair := formPairing p G rI T (wordLength d (phi H)) (phi H) M
      (wordVarTable p G rI T d (phi H)) (constantWeights H w_mult) e_i H
    let addr_uv := firstBlockAddress d (phi H) u v (pw p e_i)
    let addr_vu := firstBlockAddress d (phi H) v u (pw p e_i)
    Γ ⊢[PRAAx]
      lt v (phi H) ⋏ neg (u ≐ v) ⋏
      (entry F_pair addr_uv ≐ coeffUnit p G rI T) ⋏
      (entry F_pair addr_vu ≐ coeffZero p G) ⋏
      neg (entry F_pair addr_uv ≐ entry F_pair addr_vu) := by
  intro rI w_I Z_I M e_i T_i v F_pair addr_uv addr_vu
  have hni' := negative_power_route_not_involution p H e_i u hH hp nd hni hu
  have hv := hni'.andE₁
  have hne_uv := hni'.andE₂.andE₁
  have hno_inv := hni'.andE₂.andE₂
  have he_u := tower_fourier_first_block_entry p G N A I a T S₀ m H E_gaps r scale w_mult Z_k d i u
    hp hG hGI hI sizeG ha hA1 highp hm hH nd rootk norm hi he room hu
  have he_v := tower_fourier_first_block_entry p G N A I a T S₀ m H E_gaps r scale w_mult Z_k d i v
    hp hG hGI hI sizeG ha hA1 highp hm hH nd rootk norm hi he room hv
  have h_uv : Γ ⊢[PRAAx] entry F_pair addr_uv ≐ coeffUnit p G rI T := he_u.andE₁
  have h_vu : Γ ⊢[PRAAx] entry F_pair addr_vu ≐ coeffZero p G := by
    have hall := he_v.andE₂
    ipra_elim hall at u with [hu, hno_inv] using
      [subst_entry, subst_firstBlockAddress, pw]
  have hG1 := le_trans Common.one_le_two hG
  have hrI : Γ ⊢[PRAAx] lt rI (pw p G) := generator_relation_lt p G _ (le_trans Common.one_le_two hp.andE₁)
  have hne_nz := coeff_unit_ne_zero p G rI T hp.andE₁ hG1 hrI
  have hne_entries : Γ ⊢[PRAAx] neg (entry F_pair addr_uv ≐ entry F_pair addr_vu) :=
    .impI (hne_nz.wk.impE (h_uv.wk.eqSymm.eqTrans (Prf.hyp0.eqTrans h_vu.wk)))
  exact .andI hv (.andI hne_uv (.andI h_uv (.andI h_vu hne_entries)))

/-- No scalar-entry matrix in any valid packet `(p, F_sc, R_sc, S_sc)` can match the
cyclotomic tower pairing on both symmetric first-block addresses `addr_uv` and `addr_vu`. -/
theorem fourier_first_block_not_scalar [Coefficients] [ModularCoefficients]
    [MonicCoefficients] [CoordinateCoefficients]
    (p G N A I a T S₀ m H E_gaps r scale w_mult Z_k d i u : PTm n)
    (F_sc R_sc S_sc M_sc C_sc W_sc m_sc : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G)
    (hI : Γ ⊢[PRAAx] le one I) (sizeG : Γ ⊢[PRAAx] lt (succ G) N)
    (ha : Γ ⊢[PRAAx] le two a) (hA1 : Γ ⊢[PRAAx] entry A a ≐ one)
    (highp : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift p) (entry (Syn.shift A) (var 0))))
    (hm : Γ ⊢[PRAAx] le I (pw p m))
    (hH : Γ ⊢[PRAAx] le one H) (nd : Γ ⊢[PRAAx] neg (dvd p H))
    (rootk :
      let r1 := generatorRelation p a (residueVector p a A)
      Γ ⊢[PRAAx] separatedPowers p a r1 S₀ Z_k H)
    (norm : Γ ⊢[PRAAx] rem (H * w_mult * (scale * scale)) p ≐ one)
    (hi : Γ ⊢[PRAAx] lt i r) (he : Γ ⊢[PRAAx] le one (entry E_gaps i))
    (room : Γ ⊢[PRAAx] le (succ (pw p (entry E_gaps i))) d)
    (hu : Γ ⊢[PRAAx] lt u (phi H))
    (hni : Γ ⊢[PRAAx] neg (rem (pw p (entry E_gaps i + entry E_gaps i)) H ≐ rem one H))
    (hF_sc : Γ ⊢[PRAAx] le one F_sc) (hR_sc : Γ ⊢[PRAAx] lt R_sc (pw p F_sc))
    (hu_sc : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m_sc) ⟶
      entry (entry (Syn.shift M_sc) (var 0)) (Syn.shift u) ≐
        coeffScale (Syn.shift p) (Syn.shift F_sc)
          (entry (entry (Syn.shift C_sc) (var 0)) (Syn.shift u))
          (basis (Syn.shift p) (Syn.shift F_sc) zero)))
    (hv_sc :
      let v := entry (unitAction H (negativePower p H (entry E_gaps i))) u
      Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m_sc) ⟶
        entry (entry (Syn.shift M_sc) (var 0)) (Syn.shift v) ≐
          coeffScale (Syn.shift p) (Syn.shift F_sc)
            (entry (entry (Syn.shift C_sc) (var 0)) (Syn.shift v))
            (basis (Syn.shift p) (Syn.shift F_sc) zero))) :
    let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
    let w_I := coeffPower p G rI T (basis p G one) (pw p m)
    let Z_I := packedEval p G rI T w_I a Z_k
    let M := fourierTable p G rI T (phi H) H Z_I (labels H) scale
    let e_i := entry E_gaps i
    let T_i := unitAction H (negativePower p H e_i)
    let v := entry T_i u
    let F_pair := formPairing p G rI T (wordLength d (phi H)) (phi H) M
      (wordVarTable p G rI T d (phi H)) (constantWeights H w_mult) e_i H
    let F_sc_pair := formPairing p F_sc R_sc S_sc (wordLength d (phi H)) (phi H) M_sc
      (wordVarTable p F_sc R_sc S_sc d (phi H)) W_sc e_i m_sc
    let addr_uv := firstBlockAddress d (phi H) u v (pw p e_i)
    let addr_vu := firstBlockAddress d (phi H) v u (pw p e_i)
    Γ ⊢[PRAAx] neg ((entry F_sc_pair addr_uv ≐ entry F_pair addr_uv) ⋏
      (entry F_sc_pair addr_vu ≐ entry F_pair addr_vu)) := by
  intro rI w_I Z_I M e_i T_i v F_pair F_sc_pair addr_uv addr_vu
  have hasym := fourier_first_block_asymmetry p G N A I a T S₀ m H E_gaps r scale w_mult Z_k d i u
    hp hG hGI hI sizeG ha hA1 highp hm hH nd rootk norm hi he room hu hni
  have hv := hasym.andE₁
  have hne := hasym.andE₂.andE₂.andE₂.andE₂
  have hsym := scalar_form_pairing_first_block_symmetric p F_sc R_sc S_sc d (phi H) M_sc C_sc W_sc
    e_i m_sc u v hp hF_sc hR_sc he room hu hv hu_sc hv_sc
  refine .impI ?_
  have heq : (_ ⊢[PRAAx] entry F_pair addr_uv ≐ entry F_pair addr_vu) :=
    (Prf.andE₁ Prf.hyp0).eqSymm.eqTrans (hsym.wk.eqTrans (Prf.andE₂ Prf.hyp0))
  exact hne.wk.impE heq

/-- Primality of `5` proved internally via `lpf_dvd`, `two_le_lpf`, and `PhiTwo.le4_cases`. -/
theorem prime_five : Γ ⊢[PRAAx] prime (num 5 : PTm n) := by
  have d := lpf_dvd (Γ := Γ) (three : PTm n)
  have l := two_le_lpf (Γ := Γ) (num 5 : PTm n)
  refine prime_congr ?_ (lpf_prime three)
  refine .orE (lt_or_eq_of_le d.andE₂) ?_ Prf.hyp0
  have d0 : (lt (lpf (num 5)) (num 5) :: Γ) ⊢[PRAAx] dvd (lpf (num 5)) (num 5) := d.andE₁.wk
  have l0 : (lt (lpf (num 5)) (num 5) :: Γ) ⊢[PRAAx] le two (lpf (num 5)) := l.wk
  have hle : (lt (lpf (num 5)) (num 5) :: Γ) ⊢[PRAAx] le (lpf (num 5)) four :=
    Order.le_of_lt_succ Prf.hyp0
  have r2 : (lt (lpf (num 5)) (num 5) :: Γ) ⊢[PRAAx] rem (num 5) two ≐ one :=
    rem_eq' Common.two_pos (q := two) (by ipra_ring) (le_refl two)
  have r3 : (lt (lpf (num 5)) (num 5) :: Γ) ⊢[PRAAx] rem (num 5) three ≐ two :=
    rem_eq' (Common.succ_pos two) (q := one) (by ipra_ring) (le_refl three)
  have r4 : (lt (lpf (num 5)) (num 5) :: Γ) ⊢[PRAAx] rem (num 5) four ≐ one :=
    rem_eq' (Common.succ_pos three) (q := one) (by ipra_ring)
      (le_trans (le_succ_self two) (le_succ_self three))
  refine .orE (le4_cases hle) ?_ (.orE Prf.hyp0 ?_ (.orE Prf.hyp0 ?_ (.orE Prf.hyp0 ?_ ?_)))
  · exact succ_ne_zero' _ ((monus_zero two).eqSymm.eqTrans (le_congr (.eqRefl two) Prf.hyp0 l0.wk))
  · exact succ_ne_zero' _
      (((succ_monus_succ one zero).eqTrans (monus_zero one)).eqSymm.eqTrans
        (le_congr (.eqRefl two) Prf.hyp0 l0.wk.wk))
  · exact succ_ne_zero' _ (r2.wk.wk.wk.eqSymm.eqTrans
      ((congrAp2 remF (.eqRefl _) Prf.hyp0.eqSymm).eqTrans d0.wk.wk.wk))
  · exact succ_ne_zero' _ (r3.wk.wk.wk.wk.eqSymm.eqTrans
      ((congrAp2 remF (.eqRefl _) Prf.hyp0.eqSymm).eqTrans d0.wk.wk.wk.wk))
  · exact succ_ne_zero' _ (r4.wk.wk.wk.wk.eqSymm.eqTrans
      ((congrAp2 remF (.eqRefl _) Prf.hyp0.eqSymm).eqTrans d0.wk.wk.wk.wk))

theorem phi_five : Γ ⊢[PRAAx] phi (num 5 : PTm n) ≐ four :=
  (phi_prime prime_five).eqTrans ((succ_monus_succ _ _).eqTrans (monus_zero _))

private theorem p3_H5_arith (e_i : PTm n) (he1 : Γ ⊢[PRAAx] e_i ≐ one) :
    Γ ⊢[PRAAx]
      neg (dvd (num 3) (num 5)) ⋏
      le one e_i ⋏
      le (succ (pw (num 3) e_i)) (num 4) ⋏
      lt zero (phi (num 5)) ⋏
      neg (rem (pw (num 3) (e_i + e_i)) (num 5) ≐ rem one (num 5)) := by
  have nd : Γ ⊢[PRAAx] neg (dvd (num 3) (num 5)) := by
    refine .impI ?_
    have r : ((dvd (num 3) (num 5)) :: Γ) ⊢[PRAAx] rem (num 5) (num 3) ≐ two :=
      rem_eq' (Common.succ_pos two) (q := one) (by ipra_ring) (le_refl (num 3))
    exact succ_ne_zero' _ (r.eqSymm.eqTrans Prf.hyp0)
  have he_le : Γ ⊢[PRAAx] le one e_i := le_congr (.eqRefl one) he1.eqSymm (le_refl one)
  have hroom : Γ ⊢[PRAAx] le (succ (pw (num 3) e_i)) (num 4) := by
    have hp3 : Γ ⊢[PRAAx] pw (num 3) e_i ≐ num 3 :=
      (congrAp2 powF he1 (.eqRefl _)).eqTrans (pw_one (num 3))
    exact le_congr (congrSucc hp3).eqSymm (.eqRefl (num 4)) (le_refl (num 4))
  have hphi0 : Γ ⊢[PRAAx] lt zero (phi (num 5)) :=
    lt_congr (.eqRefl zero) phi_five.eqSymm (Common.one_le_succ three)
  have hni : Γ ⊢[PRAAx] neg (rem (pw (num 3) (e_i + e_i)) (num 5) ≐ rem one (num 5)) := by
    refine .impI ?_
    have hexp : Γ ⊢[PRAAx] e_i + e_i ≐ two := (congrAdd he1 he1).eqTrans (by ipra_ring)
    have hp9 : Γ ⊢[PRAAx] pw (num 3) (e_i + e_i) ≐ (num 5) * one + four :=
      (congrAp2 powF hexp (.eqRefl _)).eqTrans
        ((pw_succ (num 3) one).eqTrans ((congrMul (pw_one _) (.eqRefl _)).eqTrans (by ipra_ring)))
    have hr4 : Γ ⊢[PRAAx] rem (pw (num 3) (e_i + e_i)) (num 5) ≐ four :=
      rem_eq' (Common.succ_pos four) hp9 (le_refl (num 5))
    have hr1 : Γ ⊢[PRAAx] rem one (num 5) ≐ one :=
      rem_eq' (Common.succ_pos four) (q := zero) (by ipra_ring)
        (le_trans (le_succ_self two) (le_trans (le_succ_self three) (le_succ_self four)))
    have h41 : ((rem (pw (num 3) (e_i + e_i)) (num 5) ≐ rem one (num 5)) :: Γ) ⊢[PRAAx] four ≐ one :=
      hr4.wk.eqSymm.eqTrans (Prf.hyp0.eqTrans hr1.wk)
    exact succ_ne_zero' _ (succ_inj h41)
  exact .andI nd (.andI he_le (.andI hroom (.andI hphi0 hni)))

/-- Concrete four-site witness `p = 3, H = 5, d = 4, e_i = 1, u = 0`:
discharges primality, non-divisibility, `φ(5) = 4`, degree room, and non-involution
internally and yields first-block asymmetry `(unit, zero)`. -/
theorem four_site_asymmetry_p3_H5 [Coefficients] [ModularCoefficients]
    [MonicCoefficients] [CoordinateCoefficients]
    (G N A I a T S₀ m E_gaps r scale w_mult Z_k i : PTm n)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G)
    (hI : Γ ⊢[PRAAx] le one I) (sizeG : Γ ⊢[PRAAx] lt (succ G) N)
    (ha : Γ ⊢[PRAAx] le two a) (hA1 : Γ ⊢[PRAAx] entry A a ≐ one)
    (highp : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (num 3)) (entry (Syn.shift A) (var 0))))
    (hm : Γ ⊢[PRAAx] le I (pw (num 3) m))
    (rootk :
      let r1 := generatorRelation (num 3) a (residueVector (num 3) a A)
      Γ ⊢[PRAAx] separatedPowers (num 3) a r1 S₀ Z_k (num 5))
    (norm : Γ ⊢[PRAAx] rem ((num 5) * w_mult * (scale * scale)) (num 3) ≐ one)
    (hi : Γ ⊢[PRAAx] lt i r) (he : Γ ⊢[PRAAx] entry E_gaps i ≐ one) :
    let p := (num 3 : PTm n)
    let H := (num 5 : PTm n)
    let d := (num 4 : PTm n)
    let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
    let w_I := coeffPower p G rI T (basis p G one) (pw p m)
    let Z_I := packedEval p G rI T w_I a Z_k
    let M := fourierTable p G rI T (phi H) H Z_I (labels H) scale
    let e_i := entry E_gaps i
    let T_i := unitAction H (negativePower p H e_i)
    let v := entry T_i zero
    let F_pair := formPairing p G rI T (wordLength d (phi H)) (phi H) M
      (wordVarTable p G rI T d (phi H)) (constantWeights H w_mult) e_i H
    let addr_uv := firstBlockAddress d (phi H) zero v (pw p e_i)
    let addr_vu := firstBlockAddress d (phi H) v zero (pw p e_i)
    Γ ⊢[PRAAx]
      (phi H ≐ d) ⋏
      lt v (phi H) ⋏ neg (zero ≐ v) ⋏
      (entry F_pair addr_uv ≐ coeffUnit p G rI T) ⋏
      (entry F_pair addr_vu ≐ coeffZero p G) ⋏
      neg (entry F_pair addr_uv ≐ entry F_pair addr_vu) := by
  have har := p3_H5_arith (entry E_gaps i) he
  have hasym := fourier_first_block_asymmetry (num 3) G N A I a T S₀ m (num 5) E_gaps r scale w_mult
    Z_k (num 4) i zero prime_three hG hGI hI sizeG ha hA1 highp hm (Common.one_le_succ four)
    har.andE₁ rootk norm hi har.andE₂.andE₁ har.andE₂.andE₂.andE₁ har.andE₂.andE₂.andE₂.andE₁
    har.andE₂.andE₂.andE₂.andE₂
  exact .andI phi_five hasym

/-- Concrete four-site scalar impossibility at `p = 3, H = 5, d = 4, e_i = 1, u = 0`. -/
theorem four_site_not_scalar_p3_H5 [Coefficients] [ModularCoefficients]
    [MonicCoefficients] [CoordinateCoefficients]
    (G N A I a T S₀ m E_gaps r scale w_mult Z_k i : PTm n)
    (F_sc R_sc S_sc M_sc C_sc W_sc m_sc : PTm n)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G)
    (hI : Γ ⊢[PRAAx] le one I) (sizeG : Γ ⊢[PRAAx] lt (succ G) N)
    (ha : Γ ⊢[PRAAx] le two a) (hA1 : Γ ⊢[PRAAx] entry A a ≐ one)
    (highp : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (num 3)) (entry (Syn.shift A) (var 0))))
    (hm : Γ ⊢[PRAAx] le I (pw (num 3) m))
    (rootk :
      let r1 := generatorRelation (num 3) a (residueVector (num 3) a A)
      Γ ⊢[PRAAx] separatedPowers (num 3) a r1 S₀ Z_k (num 5))
    (norm : Γ ⊢[PRAAx] rem ((num 5) * w_mult * (scale * scale)) (num 3) ≐ one)
    (hi : Γ ⊢[PRAAx] lt i r) (he : Γ ⊢[PRAAx] entry E_gaps i ≐ one)
    (hF_sc : Γ ⊢[PRAAx] le one F_sc) (hR_sc : Γ ⊢[PRAAx] lt R_sc (pw (num 3) F_sc))
    (hu_sc : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m_sc) ⟶
      entry (entry (Syn.shift M_sc) (var 0)) zero ≐
        coeffScale (Syn.shift (num 3)) (Syn.shift F_sc)
          (entry (entry (Syn.shift C_sc) (var 0)) zero)
          (basis (Syn.shift (num 3)) (Syn.shift F_sc) zero)))
    (hv_sc :
      let v := entry (unitAction (num 5) (negativePower (num 3) (num 5) (entry E_gaps i))) zero
      Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m_sc) ⟶
        entry (entry (Syn.shift M_sc) (var 0)) (Syn.shift v) ≐
          coeffScale (Syn.shift (num 3)) (Syn.shift F_sc)
            (entry (entry (Syn.shift C_sc) (var 0)) (Syn.shift v))
            (basis (Syn.shift (num 3)) (Syn.shift F_sc) zero))) :
    let p := (num 3 : PTm n)
    let H := (num 5 : PTm n)
    let d := (num 4 : PTm n)
    let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
    let w_I := coeffPower p G rI T (basis p G one) (pw p m)
    let Z_I := packedEval p G rI T w_I a Z_k
    let M := fourierTable p G rI T (phi H) H Z_I (labels H) scale
    let e_i := entry E_gaps i
    let T_i := unitAction H (negativePower p H e_i)
    let v := entry T_i zero
    let F_pair := formPairing p G rI T (wordLength d (phi H)) (phi H) M
      (wordVarTable p G rI T d (phi H)) (constantWeights H w_mult) e_i H
    let F_sc_pair := formPairing p F_sc R_sc S_sc (wordLength d (phi H)) (phi H) M_sc
      (wordVarTable p F_sc R_sc S_sc d (phi H)) W_sc e_i m_sc
    let addr_uv := firstBlockAddress d (phi H) zero v (pw p e_i)
    let addr_vu := firstBlockAddress d (phi H) v zero (pw p e_i)
    Γ ⊢[PRAAx] neg ((entry F_sc_pair addr_uv ≐ entry F_pair addr_uv) ⋏
      (entry F_sc_pair addr_vu ≐ entry F_pair addr_vu)) := by
  have har := p3_H5_arith (entry E_gaps i) he
  exact fourier_first_block_not_scalar (num 3) G N A I a T S₀ m (num 5) E_gaps r scale w_mult
    Z_k (num 4) i zero F_sc R_sc S_sc M_sc C_sc W_sc m_sc
    prime_three hG hGI hI sizeG ha hA1 highp hm (Common.one_le_succ four)
    har.andE₁ rootk norm hi har.andE₂.andE₁ har.andE₂.andE₂.andE₁ har.andE₂.andE₂.andE₂.andE₁
    har.andE₂.andE₂.andE₂.andE₂ hF_sc hR_sc
    (by simpa only [Syn.shift, PTm.subst_zero] using hu_sc) hv_sc

end CyclotomicFirstBlockAsymmetry

#print axioms first_block_word_valid
#print axioms first_block_address_lt
#print axioms first_block_word_digit
#print axioms first_block_address_injective
#print axioms word_var_table_at
#print axioms word_var_pair_product
#print axioms pair_monomial_at
#print axioms form_pairing_word_vars
#print axioms form_pairing_first_block_entry
#print axioms fixed_frobenius_gram_symmetric
#print axioms scalar_frobenius_gram_symmetric
#print axioms scalar_form_pairing_first_block_symmetric
#print axioms coeff_unit_ne_zero
#print axioms negative_power_route_square_residue
#print axioms negative_power_route_not_involution
#print axioms tower_fourier_first_block_entry
#print axioms fourier_first_block_asymmetry
#print axioms fourier_first_block_not_scalar
#print axioms prime_five
#print axioms phi_five
#print axioms four_site_asymmetry_p3_H5
#print axioms four_site_not_scalar_p3_H5

end LeanProofs.IPRA.Algebra.FiniteSeries
