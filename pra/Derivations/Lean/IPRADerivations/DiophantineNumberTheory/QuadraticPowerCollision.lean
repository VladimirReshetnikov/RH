import IPRADerivations.DiophantineNumberTheory.QuadraticGenerator
import IPRADerivations.Algebra.QuadraticFraction
import IPRADerivations.Core.Pigeonhole
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.SumReflect
import IPRADerivations.Foundations.BlockCoordinates

/-! # The first collision of quadratic powers modulo K

The powers of β, with β² = β − T, have at most K² pairs of residues.
A collision at i < j gives a period j − i starting at i. Taking a
positive multiple of this period at least i produces an idempotent. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.DiophantineNumberTheory.QuadraticGenerator

open_ipra
open SignedEuclidean (remainder subst_remainder remainder_range)
open LeanProofs.IPRA.MultiSums (lift3 at_pair)
open LeanProofs.IPRA.Foundations.BlockCoordinates (unpack_label)
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (integral)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def powerRe (T i : PTm n) := left T i (ZT.ofNat one) (ZT.ofNat zero)
def powerIm (T i : PTm n) := right T i (ZT.ofNat one) (ZT.ofNat zero)

ipra_subst [powerRe,powerIm] [subst_left,subst_right,ZT.subst_ofNat]

def power (T i : PTm n) : QT n := ⟨powerRe T i, powerIm T i⟩

def samePower (T K i j : PTm n) : Fm PTm n :=
  remainder (powerRe T i) K ≐ remainder (powerRe T j) K ⋏
  remainder (powerIm T i) K ≐ remainder (powerIm T j) K

ipra_subst samePower [subst_remainder,subst_powerRe,subst_powerIm]

private def label (T K i : PTm n) :=
  remainder (powerRe T i) K * K + remainder (powerIm T i) K

ipra_subst label [subst_remainder,subst_powerRe,subst_powerIm]

private def labels : PTm 2 := lift3 (label (var 1) (var 2) (var 0))

private theorem label_at (T K i : PTm n) :
    Γ ⊢[PRAAx] inst2 labels i (pairT T K) ≐ label T K i := by
  have e := at_pair (Γ := Γ) (label (var 1) (var 2) (var 0)) i T K
  simp only [inst3,subst_label,Syn.subst_var] at e
  exact e

private theorem labels_range (T K : PTm n) (hk : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] Permutation.rangeAll labels (K*K) (pairT T K) := by
  refine .allI ?_
  rw [shift_pairT,show Syn.shift (K*K) = Syn.shift K * Syn.shift K from PTm.subst_mul _ _ _]
  have p := Order.shift_one_le hk
  exact lt_congr (label_at _ _ _).eqSymm (.eqRefl _)
    (Order.mul_add_lt_mul (remainder_range _ _ p) (remainder_range _ _ p))

def collisionI (T K : PTm n) := Pigeonhole.phpI labels (K*K) (pairT T K)
def collisionJ (T K : PTm n) := Pigeonhole.phpJ labels (K*K) (pairT T K)

theorem collision (T K : PTm n) (hk : Γ ⊢[PRAAx] le one K) :
    let i := collisionI T K
    let j := collisionJ T K
    Γ ⊢[PRAAx] lt i j ⋏ le j (K*K) ⋏ samePower T K i j := by
  intro i j
  have p := Pigeonhole.pigeonhole (labels_range T K hk)
  have e := (label_at (Γ := Γ) T K i).eqSymm.eqTrans (p.andE₂.andE₂.eqTrans (label_at T K j))
  exact .andI p.andE₁ (.andI p.andE₂.andE₁ (unpack_label (remainder_range (powerIm T i) K hk)
    (remainder_range (powerIm T j) K hk) e))

def returnExponent (T K : PTm n) := (K*K) * monus (collisionJ T K) (collisionI T K)

ipra_subst returnExponent [collisionI,collisionJ,subst_pairT]

def projector (T K : PTm n) := QT.sub QT.one (power T (returnExponent T K))

open SignedEuclidean (same_remainder_difference same_residue zero_iff_same_remainder)

private def productRule (T i j k : PTm n) :=
  ZT.eq (powerRe T k)
    (powerRe T i * powerRe T j - ZT.ofNat T * powerIm T i * powerIm T j) ⋏
  ZT.eq (powerIm T k)
    (powerRe T i * powerIm T j + powerIm T i * powerRe T j + powerIm T i * powerIm T j)

ipra_subst productRule [ZT.subst_eq,ZT.subst_sub,ZT.subst_add,ZT.subst_mul,ZT.subst_ofNat,
  subst_powerRe,subst_powerIm]

private theorem product_next (T i j : PTm n) (ih : Γ ⊢[PRAAx] productRule T i j (i+j)) :
    Γ ⊢[PRAAx] productRule T i (succ j) (i+succ j) := by
  have p := step (Γ := Γ) T (i+j) (ZT.ofNat one) (ZT.ofNat zero)
  have q := step (Γ := Γ) T j (ZT.ofNat one) (ZT.ofNat zero)
  ipra_rw [add_succ i j] using [subst_productRule]
  unfold productRule at ih ⊢
  refine .andI ?_ ?_
  · ipra_zlc [powerRe,powerIm] p.andE₁ - 𝔞 T * ih.andE₂ -
      ZT.toZ Γ (powerRe T i) * q.andE₁ + ZT.toZ Γ (ZT.ofNat T * powerIm T i) * q.andE₂
  · ipra_zlc [powerRe,powerIm] p.andE₂ + ih.andE₁ + ih.andE₂ -
      ZT.toZ Γ (powerIm T i) * q.andE₁ - ZT.toZ Γ (powerRe T i + powerIm T i) * q.andE₂

private theorem product_rule (T i j : PTm n) : Γ ⊢[PRAAx] productRule T i j (i+j) := by
  ipra_induct j (by exact ⟨trivial,trivial⟩) using [subst_productRule]
  · have p := initial (Γ := Γ) T (ZT.ofNat one) (ZT.ofNat zero)
    ipra_rw [add_zero i] using [subst_productRule]
    unfold productRule
    refine .andI ?_ ?_
    · ipra_zlc [powerRe,powerIm] -ZT.toZ Γ (powerRe T i) * p.andE₁ +
        ZT.toZ Γ (ZT.ofNat T * powerIm T i) * p.andE₂
    · ipra_zlc [powerRe,powerIm] -ZT.toZ Γ (powerIm T i) * p.andE₁ -
        ZT.toZ Γ (powerRe T i + powerIm T i) * p.andE₂
  · ipra_step [ih] using [subst_productRule]
    exact product_next _ _ _ ih

theorem power_add (T i j : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm (power T (i+j))
      (QT.mul (-ZT.ofNat T) (ZT.ofNat one) (power T i) (power T j)) := by
  have h := product_rule (Γ := Γ) T i j
  unfold productRule at h
  refine .andI ?_ ?_
  · ipra_zlc [QT.mul,power] h.andE₁
  · ipra_zlc [QT.mul,power] h.andE₂

/-- Equality of residue pairs persists under multiplication by any power. -/
theorem samePower_add (T K i j t : PTm n) (hk : Γ ⊢[PRAAx] le one K)
    (h : Γ ⊢[PRAAx] samePower T K i j) :
    Γ ⊢[PRAAx] samePower T K (i+t) (j+t) := by
  let u := SignedEuclidean.quotient (powerRe T i) K - SignedEuclidean.quotient (powerRe T j) K
  let v := SignedEuclidean.quotient (powerIm T i) K - SignedEuclidean.quotient (powerIm T j) K
  have r := same_remainder_difference (powerRe T i) (powerRe T j) K hk h.andE₁
  have s := same_remainder_difference (powerIm T i) (powerIm T j) K hk h.andE₂
  have p := product_rule (Γ := Γ) T i t
  have q := product_rule (Γ := Γ) T j t
  unfold productRule at p q
  refine .andI (same_residue K _ _ (u * powerRe T t - ZT.ofNat T * v * powerIm T t) hk ?_)
    (same_residue K _ _ (u * powerIm T t + v * (powerRe T t + powerIm T t)) hk ?_)
  · ipra_zlc [u,v] p.andE₁ - q.andE₁ + ZT.toZ Γ (powerRe T t) * r -
      ZT.toZ Γ (ZT.ofNat T * powerIm T t) * s
  · ipra_zlc [u,v] p.andE₂ - q.andE₂ + ZT.toZ Γ (powerIm T t) * r +
      ZT.toZ Γ (powerRe T t + powerIm T t) * s

private theorem period_next (T K i d k : PTm n) (hk : Γ ⊢[PRAAx] le one K)
    (h : Γ ⊢[PRAAx] samePower T K i (i+d))
    (ih : Γ ⊢[PRAAx] samePower T K i (i+k*d)) :
    Γ ⊢[PRAAx] samePower T K i (i+succ k*d) := by
  have p := samePower_add T K i (i+d) (k*d) hk h
  have e : Γ ⊢[PRAAx] i+succ k*d ≐ i+d+k*d := by ipra_ring
  ipra_rw [e] using [subst_samePower]
  exact .andI (ih.andE₁.eqTrans p.andE₁) (ih.andE₂.eqTrans p.andE₂)

theorem period_multiple (T K i d k : PTm n) (hk : Γ ⊢[PRAAx] le one K)
    (h : Γ ⊢[PRAAx] samePower T K i (i+d)) :
    Γ ⊢[PRAAx] samePower T K i (i+k*d) := by
  ipra_induct k (by exact ⟨trivial,trivial⟩) using [subst_samePower]
  · ipra_rw [zero_mul,add_zero] using [subst_samePower]
    exact .andI (.eqRefl _) (.eqRefl _)
  · ipra_step [ih] with [hk,h] using [subst_samePower]
    exact period_next _ _ _ _ _ hk h ih

private theorem period_later (T K i d k : PTm n) (hk : Γ ⊢[PRAAx] le one K)
    (h : Γ ⊢[PRAAx] samePower T K i (i+d)) (hi : Γ ⊢[PRAAx] le i k) :
    Γ ⊢[PRAAx] samePower T K k (k+d) := by
  have p := samePower_add T K i (i+d) (monus k i) hk h
  have e := eq_add_of_le hi
  have f : Γ ⊢[PRAAx] k+d ≐ i+d+monus k i := by ipra_lc natEq e
  ipra_transport p with [e,f] using [subst_samePower]

/-- The returning exponent is positive, even when the collision starts at zero. -/
theorem return_laws (T K : PTm n) (hk : Γ ⊢[PRAAx] le one K) :
    let i := collisionI T K
    let m := returnExponent T K
    Γ ⊢[PRAAx] le one m ⋏ samePower T K i (i+m) ⋏ samePower T K m (m+m) := by
  intro i m
  let j := collisionJ T K
  have c := collision T K hk
  dsimp only at c
  have d := Common.one_le_monus_of_lt i j c.andE₁
  have eq := eq_add_of_le (le_of_lt c.andE₁)
  have h : Γ ⊢[PRAAx] samePower T K i (i+monus j i) := by
    ipra_rw [← eq] using [subst_samePower]
    exact c.andE₂.andE₂
  have p := period_multiple T K i (monus j i) (K*K) hk h
  have big : Γ ⊢[PRAAx] le (K*K) m :=
    le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (K*K) d)
  have hi := le_trans (le_of_lt c.andE₁) (le_trans c.andE₂.andE₁ big)
  exact .andI (le_trans (Common.one_le_mul K K hk hk) big)
    (.andI p (period_later T K i m m hk p hi))

/-- The complementary idempotent e = 1 − β^m kills β^i modulo K. -/
theorem projector_laws (T K : PTm n) (hk : Γ ⊢[PRAAx] le one K) :
    let a := -ZT.ofNat T
    let b := ZT.ofNat one
    let e := projector T K
    Γ ⊢[PRAAx] integral (QT.sub (QT.mul a b e e) e) K ⋏
      integral (QT.mul a b (power T (collisionI T K)) e) K := by
  intro a b e
  have r := return_laws T K hk
  dsimp only at r
  have p := power_add (Γ := Γ) T (returnExponent T K) (returnExponent T K)
  have q := power_add (Γ := Γ) T (collisionI T K) (returnExponent T K)
  refine .andI (.andI ((zero_iff_same_remainder hk ?_).iffMpr r.andE₂.andE₂.andE₁.eqSymm)
    ((zero_iff_same_remainder hk ?_).iffMpr r.andE₂.andE₂.andE₂.eqSymm))
    (.andI ((zero_iff_same_remainder hk ?_).iffMpr r.andE₂.andE₁.andE₁)
      ((zero_iff_same_remainder hk ?_).iffMpr r.andE₂.andE₁.andE₂))
  · ipra_zlc [a,b,e,projector,QT.sub,QT.mul,QT.one,power] -p.andE₁
  · ipra_zlc [a,b,e,projector,QT.sub,QT.mul,QT.one,power] -p.andE₂
  · ipra_zlc [a,b,e,projector,QT.sub,QT.mul,QT.one,power] q.andE₁
  · ipra_zlc [a,b,e,projector,QT.sub,QT.mul,QT.one,power] q.andE₂

#print axioms collision
#print axioms power_add
#print axioms samePower_add
#print axioms period_multiple
#print axioms return_laws
#print axioms projector_laws

end LeanProofs.IPRA.DiophantineNumberTheory.QuadraticGenerator
