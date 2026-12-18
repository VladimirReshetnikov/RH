import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.RationalFinitePart

/-! # The canonical primitive representative of finite valuations

The positive reduced fraction obtained by keeping the primes below N
depends only on the signed valuations at those primes. In particular,
repeating this restriction leaves the rational code unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.RationalFinitePart

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_le')
open LeanProofs.IPRA.Foundations.GapDecision (zabs subst_zabs)
open BinomialLcm (dvd_of_all_val_le)
open FactorVector (subst_val)
open Primes (prime)
open RationalIntegerNormalization (normalize_preserves_value)
open RationalNormalForm (wellFormed normalize_well_formed well_formed_unique positive_integer_cancel)
open RationalPrimeValuation (value subst_value)
open RationalSupMetric (numeratorOf denominatorOf subst_numeratorOf subst_denominatorOf)
open RationalValueClearing (fraction fraction_cross)
open Valuation (val prime_of_isP)
open ValuationMul (val_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N p q r A B C D : PTm n}

theorem primitive (N q : PTm n) : Γ ⊢[PRAAx] wellFormed (part N q) :=
  normalize_well_formed _ _ (positive _ _)

theorem fraction_unique (hb : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le one D)
    (e : Γ ⊢[PRAAx] A*D ≐ C*B) :
    Γ ⊢[PRAAx] fraction A B ≐ fraction C D := by
  let q := fraction A B
  let r := fraction C D
  have x : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat A*ZT.ofNat (denominatorOf q))
      (numeratorOf q*ZT.ofNat B) := normalize_preserves_value _ _ hb
  have y : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat C*ZT.ofNat (denominatorOf r))
      (numeratorOf r*ZT.ofNat D) := normalize_preserves_value _ _ hd
  apply well_formed_unique q r (normalize_well_formed _ _ hb) (normalize_well_formed _ _ hd)
  apply positive_integer_cancel _ _ _ (Common.one_le_mul _ _ hb hd)
  ipra_lc -𝔞 (D*denominatorOf r)*ZT.toZ_eq x + 𝔞 (B*denominatorOf q)*ZT.toZ_eq y +
    𝔞 (denominatorOf q*denominatorOf r)*natEq e

def sameBelow (N q r : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    ZT.eq (value (var 0) (Syn.shift q)) (value (var 0) (Syn.shift r)))

def leBelow (N q r : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    zle (value (var 0) (Syn.shift q)) (value (var 0) (Syn.shift r)))

private theorem cross_le (h : Γ ⊢[PRAAx] leBelow N q r) :
    Γ ⊢[PRAAx] le (keep N (zabs (numeratorOf q))*keep N (denominatorOf r))
      (keep N (zabs (numeratorOf r))*keep N (denominatorOf q)) := by
  have pos (u v : PTm n) := Common.pos_of_one_le (Common.one_le_mul _ _
    (positive (Γ := Γ) N (zabs (numeratorOf u))) (positive N (denominatorOf v)))
  apply dvd_le' (pos q r) _ (pos r q)
  apply dvd_of_all_val_le (pos q r) (pos r q)
  ipra_enter [on] using [subst_val,subst_keep,subst_zabs,subst_numeratorOf,subst_denominatorOf]
  ipra_scope ℓ sh Δ shifting [N,q,r]
  have hp := prime_of_isP on
  have read (u v : PTm (n+1)) := val_mul hp
    (Common.pos_of_one_le (positive N' (zabs (numeratorOf u))))
    (Common.pos_of_one_le (positive N' (denominatorOf v)))
  refine le_congr (read q' r').eqSymm (read r' q').eqSymm ?_
  ipra_cases lt_or_le ℓ N' as [hi,late] with [hp]
  · have a := (h.allOpen.wk.wk.impE hi).impE hp
    refine le_congr (congrAdd (kept _ hp hi) (kept _ hp hi)).eqSymm
      (congrAdd (kept _ hp hi) (kept _ hp hi)).eqSymm ?_
    exact a
  · exact le_congr (congrAdd (dropped _ hp late) (dropped _ hp late)).eqSymm
      (congrAdd (dropped _ hp late) (dropped _ hp late)).eqSymm (le_refl _)

theorem part_le (h : Γ ⊢[PRAAx] leBelow N q r) :
    Γ ⊢[PRAAx] le (zabs (numeratorOf (part N q))*denominatorOf (part N r))
      (denominatorOf (part N q)*zabs (numeratorOf (part N r))) := by
  let u := part N q
  let v := part N r
  let A := keep N (zabs (numeratorOf q))
  let B := keep N (denominatorOf q)
  let C := keep N (zabs (numeratorOf r))
  let D := keep N (denominatorOf r)
  have b : Γ ⊢[PRAAx] le one B := positive _ _
  have d : Γ ⊢[PRAAx] le one D := positive _ _
  have x : Γ ⊢[PRAAx] zabs (numeratorOf u)*B ≐ denominatorOf u*A := fraction_cross A b
  have y : Γ ⊢[PRAAx] zabs (numeratorOf v)*D ≐ denominatorOf v*C := fraction_cross C d
  have c : Γ ⊢[PRAAx] le (A*D) (C*B) := cross_le h
  apply Common.mul_cancel_le (Common.one_le_mul _ _ b d)
  ipra_le 𝔞 (denominatorOf u*denominatorOf v)*sl c with
    -𝔞 (D*denominatorOf v)*natEq x + 𝔞 (B*denominatorOf u)*natEq y

theorem part_unique (h : Γ ⊢[PRAAx] sameBelow N q r) : Γ ⊢[PRAAx] part N q ≐ part N r := by
  apply fraction_unique (positive _ _) (positive _ _)
  apply le_antisymm
  · apply cross_le
    unfold leBelow
    ipra_enter [hi,hp]
    have e := (h.allOpen.wk.wk.impE hi).impE hp
    exact PolynomialBisection.zle_congr rfl (ZT.toZ_eq e) (PolynomialBisection.zle_refl _)
  · apply cross_le
    unfold leBelow
    ipra_enter [hi,hp]
    have e := (h.allOpen.wk.wk.impE hi).impE hp
    exact PolynomialBisection.zle_congr (ZT.toZ_eq e) rfl (PolynomialBisection.zle_refl _)

theorem part_idempotent (N q : PTm n) : Γ ⊢[PRAAx] part N (part N q) ≐ part N q := by
  apply part_unique
  unfold sameBelow
  ipra_enter [hi,hp] using [ZT.subst_eq,subst_value,subst_part]
  exact value_part _ hp hi

#print axioms primitive
#print axioms fraction_unique
#print axioms part_le
#print axioms part_unique
#print axioms part_idempotent

end LeanProofs.IPRA.Analysis.RationalFinitePart
