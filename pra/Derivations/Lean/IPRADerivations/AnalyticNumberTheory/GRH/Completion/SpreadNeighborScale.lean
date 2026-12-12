import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTag

/-! Two equal normalized rows give an explicit scalar carrying
one original row to the other. In the order-p case the matching
is first proved on divided rows modulo p, and then lifted by p. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborScale

open_ipra
open SpreadNeighborNormalize
open SpreadNeighborPivot (scan index found missed subst_index)
open SpreadNeighborTag
open PowerResidue (res res_spec)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def change (v w : PTm 2) (p B i x y : PTm n) :=
  inst2 v (index v p i x) x * inverse (inst2 w (index w p i y) y) B

def lower (v w : PTm 2) (p i x y : PTm n) := choose v p i x (change v w p p i x y) zero

def scale (v w : PTm 2) (p i x y : PTm n) :=
  choose v p i x (change v w p (p*p) i x y)
    (lower (divide v) (divide w) p i (pairT p x) (pairT p y))

ipra_subst change [subst_index,subst_inverse]
ipra_subst lower [subst_choose,subst_change]
ipra_subst scale [subst_choose,subst_change,subst_lower]

theorem unscale (v w : PTm 2) (p B i x y t : PTm n) (hB : Γ ⊢[PRAAx] le two B)
    (unit : Γ ⊢[PRAAx] gcd (inst2 v (index v p i x) x) B ≐ one)
    (e : Γ ⊢[PRAAx] inst2 (norm v) t (data v B (index v p i x) x) ≐
      inst2 (norm w) t (data w B (index w p i y) y)) :
    Γ ⊢[PRAAx] rem (inst2 v t x) B ≐ rem (change v w p B i x y * inst2 w t y) B := by
  have read := (norm_at v _ _ _ _).eqSymm.eqTrans (e.eqTrans (norm_at w _ _ _ _))
  refine (res_spec hB unit).eqSymm.eqTrans ?_
  refine (congrAp2 remF (congrMul (.eqRefl _) read) (.eqRefl _)).eqTrans ?_
  exact (Euler.rem_mul_rem hB _ _).eqTrans (congrAp2 remF (mul_assoc _ _ _).eqSymm (.eqRefl _))

theorem lower_entry (v w : PTm 2) (p i x y t : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (e : Γ ⊢[PRAAx] reduced v p i x ≐ reduced w p i y)
    (ht : Γ ⊢[PRAAx] lt t (succ i)) :
    Γ ⊢[PRAAx] rem (inst2 v t x) p ≐ rem (lower v w p i x y * inst2 w t y) p := by
  unfold lower
  unfold reduced at e
  ipra_rcases lt_or_le (scan v p i x) (succ i) as hit | miss with [hp,e,ht]
  · ipra_rw [yes _ _ hit] at e
    ipra_rw [yes _ _ hit]
    ipra_rcases lt_or_le (scan w p i y) (succ i) as ok | bad with [hp,e,ht,hit]
    · ipra_rw [yes _ _ ok] at e
      have a := found v _ _ _ hit
      have b := found w _ _ _ ok
      exact unscale v w _ _ _ _ _ _ hp.andE₁ (unit_pivot hp a.andE₂.andE₁).andE₁
        (SpreadNeighborProfile.simple_row _ _ _ _ _ _ _ _ _ hp.andE₁
          (field _ _ _ _ _ hp a) (field _ _ _ _ _ hp b) e ht)
    · ipra_rw [no _ _ bad] at e
      exact .botE _ (succ_ne_zero e)
  · ipra_rw [no _ _ miss,zero_mul,rem_zero]
    have z := missed v _ _ _ miss
    ipra_elim z at t with [ht]

theorem lift_entry {p a b c : PTm n} (hp : Γ ⊢[PRAAx] le two p)
    (ha : Γ ⊢[PRAAx] rem a p ≐ zero) (hb : Γ ⊢[PRAAx] rem b p ≐ zero)
    (e : Γ ⊢[PRAAx] rem (quo a p) p ≐ rem (c * quo b p) p) :
    Γ ⊢[PRAAx] rem a (p*p) ≐ rem (c*b) (p*p) := by
  have pos := Common.pos_of_two_le hp
  have mul : Γ ⊢[PRAAx] c*b ≐ p*(c*quo b p)+zero := by
    refine (congrMul (.eqRefl c) (div_mod_at pos).andE₁).eqTrans ?_
    ipra_rw [hb]
    ipra_ring
  have div := div_mod_unique_at pos mul (le_trans Common.one_le_two hp)
  refine (Division.div_mod_mul pos pos).andE₂.eqTrans ?_
  refine .eqTrans ?_ (Division.div_mod_mul pos pos).andE₂.eqSymm
  exact congrAdd (congrMul (.eqRefl _) (e.eqTrans (congrAp2 remF div.andE₁.eqSymm (.eqRefl _))))
    (ha.eqTrans div.andE₂.eqSymm)

private theorem miss_at (v : PTm 2) {p i x t : PTm n}
    (miss : Γ ⊢[PRAAx] le (succ i) (scan v p i x))
    (ht : Γ ⊢[PRAAx] lt t (succ i)) : Γ ⊢[PRAAx] rem (inst2 v t x) p ≐ zero := by
  have z := missed v _ _ _ miss
  ipra_elim z at t with [ht]

private theorem distinct (v w : PTm 2) (p i x y : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (e : Γ ⊢[PRAAx] heavy v p i x ≐ reduced w p i y) : Γ ⊢[PRAAx] Fm.bot :=
  le_lt_absurd _ (le_congr e.eqSymm (.eqRefl _) (reduced_le w _ _ _ hp)) (heavy_gt _ _ _ _)

theorem entry (v w : PTm 2) (p i x y t : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (e : Γ ⊢[PRAAx] tag v p i x ≐ tag w p i y) (ht : Γ ⊢[PRAAx] lt t (succ i)) :
    Γ ⊢[PRAAx] rem (inst2 v t x) (p*p) ≐ rem (scale v w p i x y * inst2 w t y) (p*p) := by
  unfold scale
  unfold tag at e
  ipra_rcases lt_or_le (scan v p i x) (succ i) as hit | miss with [hp,e,ht]
  · ipra_rw [yes _ _ hit] at e
    ipra_rw [yes _ _ hit]
    ipra_rcases lt_or_le (scan w p i y) (succ i) as ok | bad with [hp,e,ht,hit]
    · ipra_rw [yes _ _ ok] at e
      have a := found v _ _ _ hit
      have b := found w _ _ _ ok
      exact unscale v w _ _ _ _ _ _ (two_square hp.andE₁) (unit_pivot hp a.andE₂.andE₁).andE₂
        (SpreadNeighborProfile.lifted_row _ _ _ _ _ _ _ _ _ hp.andE₁
          (square _ _ _ _ _ hp a) (square _ _ _ _ _ hp b) e ht)
    · ipra_rw [no _ _ bad] at e
      exact .botE _ (distinct _ _ _ _ _ _ hp.andE₁ e)
  · ipra_rw [no _ _ miss] at e
    ipra_rw [no _ _ miss]
    ipra_rcases lt_or_le (scan w p i y) (succ i) as bad | ok with [hp,e,ht,miss]
    · ipra_rw [yes _ _ bad] at e
      exact .botE _ (distinct _ _ _ _ _ _ hp.andE₁ e.eqSymm)
    · ipra_rw [no _ _ ok] at e
      have q := lower_entry _ _ _ _ _ _ _ hp e ht
      ipra_rw [divide_at v p t x,divide_at w p t y] at q
      exact lift_entry hp.andE₁ (miss_at v miss ht) (miss_at w ok ht) q

#print axioms entry

#print axioms lower_entry
#print axioms lift_entry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborScale
