import IPRADerivations.DiophantineNumberTheory.SignedDigit
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.OrderTactics

/-!
# Bounded-height enumeration with signed coordinates

Packet: `diophantine-number-theory/diophantine_geometry_ipra`, Theorem `thm:northcott`: "Visit each vector in
`[−B, B]^{n+1}` in a fixed lexicographic order. Retain it exactly when its gcd is one, its first nonzero entry is
positive ... an explicit numerical implementation uses a visit counter with base `(2B + 1)` digits of length
`n + 1`; subtract `B` from each digit." Here without polynomial conditions (see `NorthcottLocus` for the filter).

Visits are the codes `e < (2B + 1)^N`; digit `j` of `e` decodes to a sign `sgnOf` and a magnitude `magOf`
(`SignedDigit`). A code is retained when the decoded magnitudes have gcd `1` and every decoded sign is at most
the gcd of the preceding magnitudes (the first nonzero entry is positive); the list is the rank/select
enumeration of `Foundations/FilteredEnumeration`.

* `gv_congr_all`: pointwise-equal vectors have equal prefix gcds;
* `kS_at`, `tS_at`: the filter, a product of the gcd test and the bounded test of the sign convention;
* `signed_sound`: every listed code decodes to a normalized signed vector;
* `signed_complete`: every normalized signed vector with magnitudes `≤ B` is the decoding of a listed code;
* `signed_inj`: the list is duplicate-free; with `SignedVector.signed_vector_unique` the listed points are
  pairwise distinct as projective points.
-/

namespace LeanProofs.IPRA.DiophantineNumberTheory.SignedNorthcott

open_ipra exports
open LeanProofs.IPRA.DiophantineNumberTheory.SignedDigit (sgnOf magOf congrSg enc_dec enc_lt)
open LeanProofs.IPRA.DiophantineNumberTheory.GcdList (gv)
open LeanProofs.IPRA.DiophantineNumberTheory.DigitCode (code entriesLt code_lt code_digit)
open LeanProofs.IPRA.DiophantineNumberTheory.NorthcottNatural (congrEqb gv_congr)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank sel sel_spec sel_rank rank_lt_size)
open LeanProofs.IPRA.Foundations.BoundedReflection (allB all_intro all_reflect all_cases)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
export NorthcottNatural (gv_congr_all)

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The base `2B + 1`. -/
abbrev bse (B : PTm k) : PTm k := succ (two * B)

/-- Digit `j` of `e`, over `0 = j`, `1 = ⟨B, e⟩`. -/
abbrev dgB : PTm 2 := rem (quo (sndT (var 1)) (pw (succ (two * fstT (var 1))) (var 0))) (succ (two * fstT (var 1)))
/-- The decoded sign. -/
abbrev sgB : PTm 2 := sgnOf (fstT (var 1)) dgB
/-- The decoded magnitude. -/
abbrev mgB : PTm 2 := magOf (fstT (var 1)) dgB

/-- The digit of `e` at `j`. -/
abbrev dig (B e j : PTm k) : PTm k := rem (quo e (pw (bse B) j)) (bse B)

theorem congrSgn {B B' d d' : PTm k} (hB : Γ ⊢[PRAAx] B ≐ B') (hd : Γ ⊢[PRAAx] d ≐ d') :
    Γ ⊢[PRAAx] sgnOf B d ≐ sgnOf B' d' := congrSg (congrMonus hd hB)

theorem congrMag {B B' d d' : PTm k} (hB : Γ ⊢[PRAAx] B ≐ B') (hd : Γ ⊢[PRAAx] d ≐ d') :
    Γ ⊢[PRAAx] magOf B d ≐ magOf B' d' := congrMonus hd (congrMul (congrSgn hB hd) hB)

theorem dg_eq (j B e : PTm k) : Γ ⊢[PRAAx] rem (quo (sndT (pairT B e)) (pw (succ (two * fstT (pairT B e))) j))
    (succ (two * fstT (pairT B e))) ≐ dig B e j := by
  dsimp only [dig, bse]; ipra_congr! with [fst_pair B e, snd_pair B e]

theorem sg_at (j B e : PTm k) : Γ ⊢[PRAAx] inst2 sgB j (pairT B e) ≐ sgnOf B (dig B e j) := by
  simpa [inst2] using congrSgn (fst_pair B e) (dg_eq j B e)

theorem mg_at (j B e : PTm k) : Γ ⊢[PRAAx] inst2 mgB j (pairT B e) ≐ magOf B (dig B e j) := by
  simpa [inst2] using congrMag (fst_pair B e) (dg_eq j B e)

/-- The sign test at `i`, over `1 = ⟨B, e⟩`: the sign is at most the gcd of the preceding magnitudes. -/
abbrev tS : PTm 2 := eqb (monus (inst2 sgB (var 0) (var 1)) (gv mgB (var 0) (var 1))) zero

/-- The filter over `0 = e`, `1 = ⟨B, N⟩`. -/
abbrev kS : PTm 2 :=
  eqb (gv mgB (sndT (var 1)) (pairT (fstT (var 1)) (var 0))) one * allB tS (sndT (var 1)) (pairT (fstT (var 1)) (var 0))

theorem kS_at (e B N : PTm k) :
    Γ ⊢[PRAAx] inst2 kS e (pairT B N) ≐ eqb (gv mgB N (pairT B e)) one * allB tS N (pairT B e) := by
  dsimp only [gv, allB, kS]; simp [inst2]; ipra_congr! with [fst_pair B N, snd_pair B N]

theorem tS_at (i y : PTm k) :
    Γ ⊢[PRAAx] inst2 tS i y ≐ eqb (monus (inst2 sgB i y) (gv mgB i y)) zero := by
  simpa [inst2] using (Prf.eqRefl _ : Γ ⊢[PRAAx] eqb (monus (inst2 sgB i y) (gv mgB i y)) zero ≐ _)

/-- Every listed code `e < (2B + 1)^N` decodes to a vector with primitive magnitudes whose signs obey the
first-nonzero convention. -/
theorem signed_sound {B N r : PTm k} (hr : Γ ⊢[PRAAx] lt r (rank kS (pw (bse B) N) (pairT B N))) :
    Γ ⊢[PRAAx] lt (sel kS r (pw (bse B) N) (pairT B N)) (pw (bse B) N) ⋏
      ((gv mgB N (pairT B (sel kS r (pw (bse B) N) (pairT B N))) ≐ one) ⋏
        Fm.all (lt (var 0) (Syn.shift N) ⟶
          neg (inst2 tS (var 0) (Syn.shift (pairT B (sel kS r (pw (bse B) N) (pairT B N)))) ≐ zero))) := by
  have s := sel_spec kS hr
  have factors := Order.factors_ne_zero (Order.ne_zero_congr (kS_at _ B N) s.andE₂.andE₁)
  have f2 : Γ ⊢[PRAAx] allB tS N (pairT B (sel kS r (pw (bse B) N) (pairT B N))) ≐ one :=
    .orE (all_cases tS N _) (.botE _ (.impE factors.andE₂.wk Prf.hyp0)) Prf.hyp0
  exact .andI s.andE₁ (.andI (eq_of_eqb_ne factors.andE₁) (all_reflect tS f2))

/-- The list is duplicate-free. -/
theorem signed_inj {B N r r' : PTm k} (hr : Γ ⊢[PRAAx] lt r (rank kS (pw (bse B) N) (pairT B N)))
    (hr' : Γ ⊢[PRAAx] lt r' (rank kS (pw (bse B) N) (pairT B N)))
    (h : Γ ⊢[PRAAx] sel kS r (pw (bse B) N) (pairT B N) ≐ sel kS r' (pw (bse B) N) (pairT B N)) :
    Γ ⊢[PRAAx] r ≐ r' :=
  (sel_spec kS hr).andE₂.andE₂.eqSymm.eqTrans
    ((congrAp2 _ h (.eqRefl _)).eqTrans (sel_spec kS hr').andE₂.andE₂)

/-! ## Completeness -/

/-- The digit `s_i B + m_i` of a signed entry, over `0 = i`, `1 = ⟨B, x⟩`. -/
abbrev vS (S M : PTm 2) : PTm 2 := inst2 S (var 0) (sndT (var 1)) * fstT (var 1) + inst2 M (var 0) (sndT (var 1))

theorem vS_at (S M : PTm 2) (i B x : PTm k) :
    Γ ⊢[PRAAx] inst2 (vS S M) i (pairT B x) ≐ inst2 S i x * B + inst2 M i x := by
  rw [show inst2 (vS S M) i (pairT B x) = Syn.subst ![i, pairT B x] (vS S M) from rfl]; simp
  exact congrAdd (congrMul (congrInst2 S (.eqRefl _) (snd_pair _ _)) (fst_pair _ _))
    (congrInst2 M (.eqRefl _) (snd_pair _ _))

theorem shP (a b : PTm k) : Syn.shift (pairT a b) = pairT (Syn.shift a) (Syn.shift b) := by simp [Syn.shift]
theorem shBse (B : PTm k) : Syn.shift (bse B) = bse (Syn.shift B) := by simp [Syn.shift]

theorem bse_pos (B : PTm k) : Γ ⊢[PRAAx] bse B ≐ succ (pred (bse B)) := Common.succ_pos _

/-- Every normalized signed vector with magnitudes `≤ B` is the decoding of a listed code: its code `e`
has rank below the length, `sel (rank e) = e`, and the digits of `e` decode to the given signs and
magnitudes. -/
theorem signed_complete (S M : PTm 2) {B N x : PTm k}
    (bS : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (inst2 S (var 0) (Syn.shift x) ≐ zero) ⋎ (inst2 S (var 0) (Syn.shift x) ≐ one)))
    (zS : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ le (inst2 S (var 0) (Syn.shift x)) (inst2 M (var 0) (Syn.shift x))))
    (mB : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ le (inst2 M (var 0) (Syn.shift x)) (Syn.shift B)))
    (fS : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ le (inst2 S (var 0) (Syn.shift x)) (gv M (var 0) (Syn.shift x))))
    (hg : Γ ⊢[PRAAx] gv M N x ≐ one) :
    Γ ⊢[PRAAx] (lt (rank kS (code (vS S M) (bse B) (pairT B x) N) (pairT B N)) (rank kS (pw (bse B) N) (pairT B N)) ⋏
      (sel kS (rank kS (code (vS S M) (bse B) (pairT B x) N) (pairT B N)) (pw (bse B) N) (pairT B N) ≐
        code (vS S M) (bse B) (pairT B x) N)) ⋏
      Fm.all (lt (var 0) (Syn.shift N) ⟶
        (inst2 sgB (var 0) (pairT (Syn.shift B) (code (vS S M) (bse (Syn.shift B)) (pairT (Syn.shift B) (Syn.shift x))
          (Syn.shift N))) ≐ inst2 S (var 0) (Syn.shift x)) ⋏
        (inst2 mgB (var 0) (pairT (Syn.shift B) (code (vS S M) (bse (Syn.shift B)) (pairT (Syn.shift B) (Syn.shift x))
          (Syn.shift N))) ≐ inst2 M (var 0) (Syn.shift x))) := by
  -- the digits are below the base
  have hV : Γ ⊢[PRAAx] entriesLt (vS S M) (bse B) (pairT B x) N := by
    unfold entriesLt
    ipra_enter [hi] using [shP, shBse]
    exact lt_congr (vS_at S M _ _ _).eqSymm (.eqRefl _)
      (enc_lt (Prf.impE bS.allOpen.wk hi) (Prf.impE mB.allOpen.wk hi))
  have hVs : Γ.map Fm.shift ⊢[PRAAx] entriesLt (vS S M) (bse (Syn.shift B)) (pairT (Syn.shift B) (Syn.shift x)) (Syn.shift N) := by
    simpa [Fm.shift, Syn.shift, entriesLt, Syn.subst_subst, Syn.up_succ, Syn.up_zero, Syn.shift_var] using hV.shift
  -- decoding, entry by entry
  have dec : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (inst2 sgB (var 0) (pairT (Syn.shift B) (code (vS S M) (bse (Syn.shift B)) (pairT (Syn.shift B) (Syn.shift x))
        (Syn.shift N))) ≐ inst2 S (var 0) (Syn.shift x)) ⋏
      (inst2 mgB (var 0) (pairT (Syn.shift B) (code (vS S M) (bse (Syn.shift B)) (pairT (Syn.shift B) (Syn.shift x))
        (Syn.shift N))) ≐ inst2 M (var 0) (Syn.shift x))) := by
    ipra_enter [hi]
    have dv := (code_digit (bse_pos _) hVs.wk hi).eqTrans (vS_at S M (var 0) (Syn.shift B) (Syn.shift x))
    have ed := enc_dec (Prf.impE bS.allOpen.wk hi) (Prf.impE zS.allOpen.wk hi) (Prf.impE mB.allOpen.wk hi)
    exact .andI ((sg_at _ _ _).eqTrans ((congrSgn (.eqRefl _) dv).eqTrans ed.andE₁))
      ((mg_at _ _ _).eqTrans ((congrMag (.eqRefl _) dv).eqTrans ed.andE₂))
  have eS : Syn.shift (pairT B (code (vS S M) (bse B) (pairT B x) N)) =
      pairT (Syn.shift B) (code (vS S M) (bse (Syn.shift B)) (pairT (Syn.shift B) (Syn.shift x)) (Syn.shift N)) := by
    simp [Syn.shift]
  -- the magnitudes agree, so do their gcds and prefix gcds
  have mags : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 mgB (var 0) (Syn.shift (pairT B (code (vS S M) (bse B) (pairT B x) N))) ≐ inst2 M (var 0) (Syn.shift x)) := by
    rw [eS]; exact .allI (.impI (Prf.impE dec.allOpen.wk Prf.hyp0).andE₂)
  have g1 := (gv_congr mgB M mags).eqTrans hg
  have pre := gv_congr_all mgB M mags
  -- the sign test passes at every index
  have tst : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      neg (inst2 tS (var 0) (Syn.shift (pairT B (code (vS S M) (bse B) (pairT B x) N))) ≐ zero)) := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
    have hi : Δ ⊢[PRAAx] lt (var 0) (Syn.shift N) := Prf.hyp0
    have sgi : Δ ⊢[PRAAx] inst2 sgB (var 0) (Syn.shift (pairT B (code (vS S M) (bse B) (pairT B x) N))) ≐
        inst2 S (var 0) (Syn.shift x) := by rw [eS]; exact (Prf.impE dec.allOpen.wk hi).andE₁
    have m0 := (congrMonus sgi (Prf.impE pre.allOpen.wk (le_of_lt hi))).eqTrans (Prf.impE fS.allOpen.wk hi)
    have t1 := (tS_at (var 0) _).eqTrans (eqb_of_eq m0)
    exact .impI (succ_ne_zero' _ (t1.wk.eqSymm.eqTrans Prf.hyp0))
  have kept : Γ ⊢[PRAAx] neg (inst2 kS (code (vS S M) (bse B) (pairT B x) N) (pairT B N) ≐ zero) := by
    have v : Γ ⊢[PRAAx] inst2 kS (code (vS S M) (bse B) (pairT B x) N) (pairT B N) ≐ one := by
      ipra_rw! [kS_at _ B N, eqb_of_eq g1, all_intro tS tst]
    exact .impI (succ_ne_zero' _ (v.wk.eqSymm.eqTrans Prf.hyp0))
  have hlt := code_lt hV (le_refl N)
  exact .andI (.andI (rank_lt_size kS hlt kept) (sel_rank kS hlt kept)) dec

end LeanProofs.IPRA.DiophantineNumberTheory.SignedNorthcott
